module

public import CoreLean.WilsonLoop.Core.StepWordExpansion
public import CoreLean.WilsonLoop.Proof.DressedLoopRun
public import CoreLean.WilsonLoop.Proof.FullyDressed

/-!
# A common moved pair on the production spaces of the members — [WL] `lem:word-expansion`

In the expansion of a word ([WL] `sec:localisation-expansion`) the insertions of all members `W` of
a family are evaluated at one moved configuration `e^{iη𝐇(s, B')}U` with its current, each at the
restriction to its own dependence set `X^+_W`.  This file assumes that the moved pair lies in the
set `𝒮_n(U)` (`eq:space-of-step`) of one step `n`, on one set `X`, and passes from there to the
members: if `X` contains the sets `X^+_W`, the restrictions lie in the sets
`𝒮_{j(W)}(U)|_{X^+_W}` of `eq:production-space` for all members at once, by the inclusion of the
spaces of the steps (`lem:space-inclusion`(i)), whatever the steps `j(W) ≤ k` at which the members
were made.  The product of the norms of the insertions is then at most the product of the sizes
`S_W` at the production, and, for a pair on the whole torus about a real point of the term, at most
the product of the norms `‖Y_W‖_{(k)}`.  The last bound holds at the pairs of `𝒮_n(U)` about the
real points of the term; `eq:group-product`, which pays for the untouched members by these norms,
takes the supremum over the space of the step `k + 1`.

## Main statements

* `ParameterConstants.TubeSetting.restrict_mem_productionNbhd`: the restriction to `X^+_W` of a pair
  of `𝒮_n(U)|_X`, `k ≤ n`, lies in the set of the production of `W`.
* `ParameterConstants.TubeSetting.enorm_insertion_restrict_le_madeSize`,
  `ParameterConstants.TubeSetting.enorm_insertion_restrict_le_stepNorm`: the two bounds of an
  insertion at the restriction of a pair.
* `ParameterConstants.TubeSetting.movedPair_mem_production_and_prod_le`: the membership and the
  bounds of the products for the moved pairs, on a ball of the parameters.

## Implementation notes

The membership of the moved pair in `𝒮_n(U)|_X`, about the same `U`, is a hypothesis.  It is
expected from `eq:expansion-condition` and Core `prop:space-stability`, and is not derived here.
It is stronger than what [WL] concludes after `eq:expansion-condition`, that the moved pair is a
point of the space of the step `k`: that space (`def:dressed-loop`(iii)) contains the sets
`𝒮_k(U)` and is in general larger.  The outer variables `o` are those of the real configuration
`(U, o)` and stay fixed.  The bound by `‖Y_W‖_{(k)}` asks for a real point of the term, since the
space of the step contains the sets `𝒮_k(U)` about these only
(`DressedLoopForm.IsDressed.stepNbhdPoints_subset_stepSpace`); `S_W` and `‖Y_W‖_{(k)}` are not
compared.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `eq:space-of-step`,
  `eq:production-space`, `eq:expansion-condition`, `lem:word-expansion`, `eq:group-product`,
  `lem:space-inclusion`.
-/

public section

open Finset PiTensorProduct

open scoped Matrix.Norms.L2Operator TensorProduct ENNReal

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {L N : ℕ} {G : GaugeGroup N} {PC : ParameterConstants L} (S : PC.TubeSetting)
  {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond S.cubeSystem.size)} {k j : ℕ} {Λ : ℝ}
  (c : DressedRunConstants Λ PC.A₁ PC.p₀) (x : ℕ → ℝ) (E : Ensemble (S.cubeSystem.cellNum j) G)

/-! ### The restrictions of one pair -/

/-- **A pair of the space of a step restricts to the production spaces of the earlier groups**
([WL] `lem:space-inclusion`(i), `eq:production-space`): for a group `W` made at a step
`j(W) ≤ k ≤ n`, the restriction to `X^+_W ⊆ X` of a pair of `𝒮_n(U)|_X` lies in
`𝒮_{j(W)}(U)|_{X^+_W}`. -/
theorem restrict_mem_productionNbhd {hk : k ≤ S.cubeSystem.k} (hq₀ : 0 ≤ PC.q₀) {n : ℕ}
    (hkn : k ≤ n) (hn : n ≤ S.k) {U : GField G S.cubeSystem.size}
    {X : Finset (Site S.cubeSystem.size)} {q : PairOn N X}
    (hq : q ∈ stepNbhd G S.cubeSystem.toScales c.βd c.cF n (S.runBounds c x E n).stepRadius
      U.toConfig X)
    (W : TermGroup S.cubeSystem γ hk) (hW : W.2.dependenceSet (8 * S.cubeSystem.M) ⊆ X) :
    q.restrict hW ∈ W.productionNbhd c.toDressedLoopConstants (S.runBounds c x E) U :=
  S.stepNbhd_runBounds_subset x c E hq₀ (W.1.isLt.trans_le hkn) hn _ _
    (PairOn.restrict_mem_stepNbhd hq hW)

variable {S c x E} {t : CoreTerm S.cubeSystem G k} [Fintype κ] {d : κ → ℕ}
  {π : ∀ i, UnitaryRep G (d i)} {F : FullDressedLoopForm t γ (d := d)} {a : ℂ} {hG : G.LieInput}

/-- **An insertion at the restriction of a pair, bounded at the production** ([WL]
`eq:production-space`, `eq:production-clause`): on the term without large-field regions, for a real
configuration `(U, o)` of the step `k`, a pair `q` of `𝒮_n(U)|_X` with `k ≤ n` and a group `W` of
the form with `X^+_W ⊆ X`, `‖Y_W(q|_{X^+_W}, o)‖ ≤ S_W`. -/
theorem enorm_insertion_restrict_le_madeSize
    (hF : F.IsFullyDressed π c.toDressedLoopConstants (S.runBounds c x E) a hG)
    (hZ : t.label.NoLargeFields) (hq₀ : 0 ≤ PC.q₀) {n : ℕ} (hkn : k ≤ n) (hn : n ≤ S.k)
    {U : GField G S.cubeSystem.size} {o : ∀ j, Form1 N (S.cubeSystem.cellNum j)}
    (hU : (U, o) ∈ F.realConf k) {X : Finset (Site S.cubeSystem.size)} {q : PairOn N X}
    (hq : q ∈ stepNbhd G S.cubeSystem.toScales c.βd c.cF n (S.runBounds c x E n).stepRadius
      U.toConfig X)
    {W : TermGroup S.cubeSystem γ t.label.ord_le} (hW : W ∈ F.groups)
    (hWX : W.2.dependenceSet (8 * S.cubeSystem.M) ⊆ X) :
    ‖F.insertion W (q.restrict hWX) o‖ₑ ≤ F.madeSize W :=
  have hU' : (U, o) ∈ F.realConf (W.1 + 1) := hF.realConf_anti hZ (W.1 + 1) k W.1.isLt le_rfl hU
  hF.enorm_insertion_le_madeSize hW (p := (q.restrict hWX, o))
    (FullDressedLoopForm.mem_productionSpace_of_mem_productionNbhd hU'
      (S.restrict_mem_productionNbhd c x E hq₀ hkn hn hq W hWX))

/-- **An insertion at the restriction of a pair on the torus, bounded by the norm of the step**
([WL] `lem:space-inclusion`(i); for the untouched members of `eq:group-product`, which takes the
supremum over the space of the step `k + 1`): about a real point `(U, o)` of the term, for a pair
`q` of `𝒮_n(U)` on the torus with `k ≤ n`, `‖Y_W(q|_{X^+_W}, o)‖ ≤ ‖Y_W‖_{(k)}`.  At `n = k` it is
`DressedLoopForm.IsDressed.enorm_insertion_le_stepNorm_of_mem_stepNbhd`. -/
theorem enorm_insertion_restrict_le_stepNorm
    (hF : F.toDressedLoopForm.IsDressed π c.toDressedLoopConstants (S.runBounds c x E k) a hG)
    (hq₀ : 0 ≤ PC.q₀) {n : ℕ} (hkn : k ≤ n) (hn : n ≤ S.k)
    {U : GField G S.cubeSystem.size} {o : ∀ j, Form1 N (S.cubeSystem.cellNum j)}
    (hU : (U, o) ∈ t.realPoints) {q : PairOn N (univ : Finset (Site S.cubeSystem.size))}
    (hq : q ∈ stepNbhd G S.cubeSystem.toScales c.βd c.cF n (S.runBounds c x E n).stepRadius
      U.toConfig univ)
    (W : TermGroup S.cubeSystem γ t.label.ord_le) :
    ‖F.insertion W (q.restrict (subset_univ _)) o‖ₑ ≤ F.toDressedLoopForm.stepNorm W :=
  hF.enorm_insertion_le_stepNorm_of_mem_stepNbhd hU
    (S.stepNbhd_runBounds_subset x c E hq₀ hkn hn _ _ hq) W

/-! ### The moved pairs -/

/-- **A common moved pair lies in the production spaces of all members, and their insertions there
are bounded** ([WL] `sec:localisation-expansion`, `lem:word-expansion`, with
`lem:space-inclusion`(i)): on the term without large-field regions let `(U, o)` be a real
configuration of the step `k`, `𝔅` a finite family of groups of the form with `X^+_W ⊆ X`, and
suppose that for `‖s‖ < r` the moved pairs `(e^{iη𝐇(s, B)}U, J)|_X` lie in `𝒮_n(U)|_X`, for one
step `n ≥ k`.  Then

* for every member `W` the moved pairs on `X^+_W` lie in the set `𝒮_{j(W)}(U)|_{X^+_W}` of its
  production (`eq:production-space`);
* `∏_W ‖Y_W‖ ≤ ∏_W S_W` at each of these `s`, the same for all members, with the outer variables
  `o`;
* if `X` is the torus and `(U, o)` is a real point of the term, also `∏_W ‖Y_W‖ ≤ ∏_W ‖Y_W‖_{(k)}`
  (the norms of the untouched members in `eq:group-product`).

The membership of the moved pairs in `𝒮_n(U)|_X` is expected from `eq:expansion-condition` and Core
`prop:space-stability`, and is not derived here.  [WL] concludes only that they are points of the
space of the step `k`, which contains the sets `𝒮_k(U)` and is in general larger. -/
theorem movedPair_mem_production_and_prod_le {m : ℕ} [NeZero m]
    {ι : Type*} [Fintype ι] (𝔅 : Finset (TermGroup S.cubeSystem γ t.label.ord_le))
    (H : LocalisationField G S.cubeSystem.size m ι) (η : ℂ) (U : GField G S.cubeSystem.size)
    (B : Form1 N m) (r : ℝ) (o : ∀ j, Form1 N (S.cubeSystem.cellNum j)) (n : ℕ)
    (X : Finset (Site S.cubeSystem.size))
    (hF : F.IsFullyDressed π c.toDressedLoopConstants (S.runBounds c x E) a hG)
    (hZ : t.label.NoLargeFields) (hU : (U, o) ∈ F.realConf k) (hq₀ : 0 ≤ PC.q₀) (hkn : k ≤ n)
    (hn : n ≤ S.k)
    (h𝔅 : ∀ W ∈ 𝔅, W ∈ F.groups ∧ W.2.dependenceSet (8 * S.cubeSystem.M) ⊆ X)
    (hmaps : Set.MapsTo (H.movedPair a hG η U B X) (Metric.ball 0 r)
      (stepNbhd G S.cubeSystem.toScales c.βd c.cF n (S.runBounds c x E n).stepRadius
        U.toConfig X)) :
    (∀ W ∈ 𝔅, Set.MapsTo (H.movedPair a hG η U B (W.2.dependenceSet (8 * S.cubeSystem.M)))
      (Metric.ball 0 r) (W.productionNbhd c.toDressedLoopConstants (S.runBounds c x E) U)) ∧
    (∀ s ∈ Metric.ball 0 r,
      ∏ W ∈ 𝔅, ‖F.insertion W (H.movedPair a hG η U B
        (W.2.dependenceSet (8 * S.cubeSystem.M)) s) o‖ₑ ≤ ∏ W ∈ 𝔅, F.madeSize W) ∧
    (X = univ → (U, o) ∈ t.realPoints → ∀ s ∈ Metric.ball 0 r,
      ∏ W ∈ 𝔅, ‖F.insertion W (H.movedPair a hG η U B
        (W.2.dependenceSet (8 * S.cubeSystem.M)) s) o‖ₑ ≤
          ∏ W ∈ 𝔅, F.toDressedLoopForm.stepNorm W) := by
  refine ⟨fun W hW s hs ↦ ?_, fun s hs ↦ prod_le_prod fun W hW ↦ ?_, ?_⟩
  · exact S.restrict_mem_productionNbhd c x E hq₀ hkn hn (hmaps hs) W (h𝔅 W hW).2
  · exact enorm_insertion_restrict_le_madeSize hF hZ hq₀ hkn hn hU (hmaps hs) (h𝔅 W hW).1
      (h𝔅 W hW).2
  · rintro rfl hUt s hs
    exact prod_le_prod fun W _ ↦
      enorm_insertion_restrict_le_stepNorm hF.isDressed hq₀ hkn hn hUt (hmaps hs) W

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
