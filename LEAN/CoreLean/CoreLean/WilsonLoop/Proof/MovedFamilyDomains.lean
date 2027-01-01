module

public import CoreLean.WilsonLoop.Proof.WordProductionDomain

/-!
# Domains and sizes of the moved insertions — [WL] `lem:word-expansion`

## Main statements

* `mem_domain_and_enorm_insertion_le_madeSize` puts a pair in the domain of one insertion and
  bounds that insertion at the given outer variables.
* `movedPairsMemDomains_and_prod_le` gives domain membership for the covariant family at outer
  variables `0` and bounds the individual norms and their product on a common parameter ball.
* `movedPairsMemDomains_and_prod_le_of_noLargeFields` uses one real configuration of the old
  step on a term without large-field regions.

## Implementation notes

The union in `eq:production-space` supplies both conclusions for a member. The move need only
land in the indicated neighbourhoods. Analyticity along the move is treated separately in
`analyticOnMovedPairs_insertionFamily`.

For the touched members `𝔅(G)`, `lem:tensor-members` uses the product of the suprema of `‖Y_W‖`
over moved pairs with fields `𝐇(s, tB')`. Here we use the sizes recorded at production to
bound the norms and their product pointwise in `s`, for a fixed field `B` and a real centre `U`.
The source also allows centres `e^{iηa'}U_{k+1}` with `a'` in the complexified Lie algebra
when the pair lies in the space of the step `k + 1`. The step norms `‖Y_W‖_{(k)}` in
`eq:group-product` concern the untouched members evaluated at the unmoved background.

## References

* [WL] `def:dressed-loop`(iii), (vii), `eq:production-space`, `eq:covariance-law`,
  `lem:background-averages`, `eq:expansion-condition`, `lem:word-expansion`, `lem:tensor-members`,
  `eq:group-product`.
-/

public section

open scoped Matrix.Norms.L2Operator TensorProduct

namespace CoreLean.WilsonLoop.FullDressedLoopForm.IsFullyDressed

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] [Fintype κ] {γ : κ → List (Bond C.size)} {d : κ → ℕ}
  {π : ∀ i, UnitaryRep G (d i)} {Λ : ℝ} {c : DressedLoopConstants Λ}
  {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput} {F : FullDressedLoopForm t γ (d := d)}
  {U : GField G C.size}

/-- At any real configuration `(U, o)` of the step at which `W` was made, each pair in its
production neighbourhood about `U` lies in the domain of `W`, and the insertion at `o` is bounded
by its recorded size ([WL] `eq:production-space`, `def:dressed-loop`(iii), (vii)). -/
theorem mem_domain_and_enorm_insertion_le_madeSize (hF : F.IsFullyDressed π c bs a hG)
    {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.groups)
    {o : ∀ j, Form1 N (C.cellNum j)} (hU : (U, o) ∈ F.realConf (W.1 + 1))
    {q : PairOn N (W.2.dependenceSet (8 * C.M))} (hq : q ∈ W.productionNbhd c bs U) :
    q ∈ F.domain W ∧ ‖F.insertion W q o‖ₑ ≤ F.madeSize W := by
  have hp := mem_productionSpace_of_mem_productionNbhd hU hq
  exact ⟨hF.productionSpace_subset_domain W hW (q, o) hp,
    hF.enorm_insertion_le_madeSize hW hp⟩

variable {m : ℕ} [NeZero m] {ι : Type*} [Fintype ι] {H : LocalisationField G C.size m ι}
  {η : ℂ} {B : Form1 N m} {R : ℝ} {𝔅 : Finset (TermGroup C γ t.label.ord_le)}

/-- For the covariant insertion family of [WL] `eq:covariance-law`, the moved pairs over a real
centre `U` lie in the corresponding domains for `‖s‖ < R` (`lem:word-expansion`). The bounds for
the touched members of `lem:tensor-members` are pointwise here. At each such `s`, each insertion
norm is at most its recorded size `S_W` and the product of the norms is at most `∏ W ∈ 𝔅, S_W`.

Reality of `(U, 0)` at each production step and membership in the production
neighbourhoods are assumed here (expected from `lem:background-averages` and
`eq:expansion-condition` on the term without large-field regions). -/
theorem movedPairsMemDomains_and_prod_le (hF : F.IsFullyDressed π c bs a hG)
    (h𝔅 : ∀ W ∈ 𝔅, W ∈ F.groups) (hU : ∀ W ∈ 𝔅, (U, 0) ∈ F.realConf (W.1 + 1))
    (hD : H.MapsToProductionNbhds 𝔅 c bs a hG η U B R) :
    (hF.isDressed.insertionFamily h𝔅).MovedPairsMemDomains H a hG η U B R ∧
    (∀ s ∈ Metric.ball 0 R, ∀ W ∈ 𝔅,
      ‖F.insertion W (H.movedPair a hG η U B (W.2.dependenceSet (8 * C.M)) s) 0‖ₑ ≤ F.madeSize W) ∧
    ∀ s ∈ Metric.ball 0 R,
      (∏ W ∈ 𝔅, ‖F.insertion W (H.movedPair a hG η U B
        (W.2.dependenceSet (8 * C.M)) s) 0‖ₑ) ≤ ∏ W ∈ 𝔅, F.madeSize W := by
  have hmem (s : ι → ℂ) (hs : s ∈ Metric.ball 0 R) (W) (hW : W ∈ 𝔅) :=
    hF.mem_domain_and_enorm_insertion_le_madeSize (h𝔅 W hW) (hU W hW) (hD W hW hs)
  have hle (s : ι → ℂ) (hs : s ∈ Metric.ball 0 R) (W) (hW : W ∈ 𝔅) := (hmem s hs W hW).2
  exact ⟨fun W hW s hs ↦ (hmem s hs W hW).1, hle, fun s hs ↦ Finset.prod_le_prod (hle s hs)⟩

/-- On a term without large-field regions it suffices to assume that `(U, 0)` is real at the
old step `k` ([WL] `lem:background-averages`). Membership of the moved pairs in the production
neighbourhoods is assumed here as in `movedPairsMemDomains_and_prod_le` (expected from
`eq:expansion-condition` for `lem:word-expansion`). -/
theorem movedPairsMemDomains_and_prod_le_of_noLargeFields (hF : F.IsFullyDressed π c bs a hG)
    (hℓ : t.label.NoLargeFields) (h𝔅 : ∀ W ∈ 𝔅, W ∈ F.groups) (hU : (U, 0) ∈ F.realConf k)
    (hD : H.MapsToProductionNbhds 𝔅 c bs a hG η U B R) :
    (hF.isDressed.insertionFamily h𝔅).MovedPairsMemDomains H a hG η U B R ∧
    (∀ s ∈ Metric.ball 0 R, ∀ W ∈ 𝔅,
      ‖F.insertion W (H.movedPair a hG η U B (W.2.dependenceSet (8 * C.M)) s) 0‖ₑ ≤ F.madeSize W) ∧
    ∀ s ∈ Metric.ball 0 R,
      (∏ W ∈ 𝔅, ‖F.insertion W (H.movedPair a hG η U B
        (W.2.dependenceSet (8 * C.M)) s) 0‖ₑ) ≤ ∏ W ∈ 𝔅, F.madeSize W :=
  hF.movedPairsMemDomains_and_prod_le h𝔅 (fun W _ ↦ hF.realConf_subset_realConf_made hℓ W hU) hD

end CoreLean.WilsonLoop.FullDressedLoopForm.IsFullyDressed
