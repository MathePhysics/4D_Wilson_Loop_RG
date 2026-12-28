module

public import CoreLean.RemBondSmall
public import CoreLean.UnitFormSetting

@[expose] public section

/-! # The hypothesis of `lem:unit-average-bond` at a quadruple of `𝔔`

`lem:remainder-local`(ii): "the maps … are defined near every bond of `𝖼(𝒪)` whose box `Δ'_c` lies in `Y`". At a
quadruple `Φ ∈ 𝔔(□, 0)` small on `□̃⁹` (`QSmall`) and a bond `c ∈ 𝖼(𝒪)` whose bond `b₀(c)` has its first end in
`□̃^r`, `r ≤ 8`, the configuration is `e^{iB}U₀` with `SmallWith` on `□̃⁹`, which contains the box of `c`
(`bond_small_of_admissible`), and `Mⁿ(Φ.U)` satisfies the hypothesis `BondHyp` at `c` (`bondHyp_small`). This holds
for every quadruple of `𝔔`, in particular for the gauge transform of an admissible quadruple which is admissible.
* `bondHyp_of_QSmall`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

/-- **`BondHyp` at `Mⁿ(Φ.U)`** at a bond `c ∈ 𝖼(𝒪)` with `b₀(c)` in `□̃^r`, `r ≤ 8`, of a cube `□` of the domain with
`Φ ∈ 𝔔(□, 0)` small on `□̃⁹` with `α + α₁ < c`. -/
theorem bondHyp_of_QSmall {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (hh : 1 ≤ h) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw →
      ∀ {r : ℕ}, r ≤ 8 → r + 3 ≤ S.R → ∀ (q : Cube (walkSeq S n mw hmw hC) hM hR),
      (toDomainsDirichlet _ hM hR hD).InD q → ∀ (Φ : Quad (walkSeq S n mw hmw hC) N), Φ ∈ QSmall G c 9 q →
      ∀ (c' : {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n}),
      LayerBump.initialFine (oldSeq S n) (lbc hn c') ∈ enl (S := walkSeq S n mw hmw hC) q r →
      ∃ (u : Site (nn (hS S) S.mT S.k n) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N (nn (hS S) S.mT S.k n)),
        BondHyp G (hS S) rM (RetainedUnit.cm (hS S) S.mT S.k n c'.1) c'.1.1 (Vq (hS S) S.mT S.k Φ.U n) u A := by
  obtain ⟨cb, hcb, HB⟩ := bondHyp_small G hGc hN h hh hrM
  refine ⟨cb, hcb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML r hr8 hRr q hq Φ hΦ c' hx0
  obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB0, hSW, hbox⟩ :=
    bond_small_of_admissible G S hn mw hmw hC hD hlev hR2 hRM hML hr8 hRr q hq Φ hΦ c' hx0
  exact HB (walkSeq S n mw hmw hC) hSh hlev hn.le hα hα₁ hαc hSW Φ.U hUB0 _ _ hbox

end WalkFamilies
end CoreLean
