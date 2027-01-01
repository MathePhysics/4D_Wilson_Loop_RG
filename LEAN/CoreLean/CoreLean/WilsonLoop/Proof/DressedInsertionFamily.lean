module

public import CoreLean.WilsonLoop.Core.MovedPairAnalytic
public import CoreLean.WilsonLoop.Proof.FullyDressed

/-!
# The insertions of a dressed loop as a covariant analytic family — [WL] `def:dressed-loop`(iii)

The expansion of a word at the step ([WL] `lem:word-expansion`) reads the insertions `Y_W` of the
members of a family `𝔅` of groups as a `CovariantInsertionFamily` which is analytic along the
moved pairs `(e^{iη𝐇(s, B')}U, J)`.  This file builds that family from a dressed loop, at the
outer variables `0`.

## Main definitions

* `DressedLoopForm.IsDressed.insertionFamily`: the insertions `q ↦ Y_W(q, 0)` of the members of a
  finite family of groups of a dressed loop, on the dependence sets `X^+_W` and the domains of the
  form.  Its projections are the `simp` lemmas `insertionFamily_X`, `insertionFamily_D` and
  `insertionFamily_Y`.

## Main statements

* `FullDressedLoopForm.IsFullyDressed.analyticOnMovedPairs_insertion`: the insertion of one group,
  at any outer variables `o`, is analytic along the moved pairs which lie in the set
  `𝒮_j(U)|_{X^+_W}` about a real configuration `(U, o)` of the step `j = j(W)`.
* `FullDressedLoopForm.IsFullyDressed.analyticOnMovedPairs_insertionFamily`: the same for the
  family.
* `FullDressedLoopForm.IsFullyDressed.exists_analyticInsertionFamily`: on the term without
  large-field regions, about a real configuration `(U, 0)` of the step `k`.

## Implementation notes

* **Two sets of pairs.**  The insertions are holomorphic on each set `𝒮_j(U)|_{X^+_W}` of
  `eq:production-space`, and covariant on the domain of the form, which contains the union of these
  sets.  Holomorphy on the whole domain is not a clause of the class, so the analyticity is proved
  on the set about `U` and only the membership of the moved pairs is passed on to the domain.
* **The outer variables.**  The gauge transformations rotate the outer variables by the adjoint
  action, which fixes `0` (`Scales.adLatticeForms_zero`).  At a general value the covariance law
  relates the insertions at two values of the outer variables, and the insertions at one value are
  no covariant family.
* **The membership** of the moved pairs in the sets `𝒮_j(U)|_{X^+_W}` is a hypothesis; in [WL] it
  comes from `eq:expansion-condition`.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `def:dressed-loop`(iii),
  `eq:production-space`, `eq:covariance-law`, `lem:background-averages`, `eq:expansion-condition`,
  `lem:word-expansion`.
-/

@[expose] public section

open Metric Set

open scoped Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {Λ : ℝ} {κ : Type*} [DecidableEq κ]
  [Fintype κ] {γ : κ → List (Bond C.size)} {k : ℕ} {t : CoreTerm C G k} {d : κ → ℕ}
  {π : ∀ i, UnitaryRep G (d i)} {c : DressedLoopConstants Λ} {a : ℂ} {hG : G.LieInput}

/-! ### The covariant family -/

namespace DressedLoopForm.IsDressed

variable {F : DressedLoopForm t γ (d := d)} {b : DressedLoopBounds}
  {𝔅 : Finset (TermGroup C γ t.label.ord_le)}

/-- **The insertion of a group at the outer variables `0` is covariant** on its domain ([WL]
`eq:covariance-law`): the adjoint action on the outer variables fixes `0`. -/
theorem isCovariantInsertion (hF : F.IsDressed π c b a hG) {W : TermGroup C γ t.label.ord_le}
    (hW : W ∈ F.groups) :
    IsCovariantInsertion ℂ γ (fun i ↦ (π i).toGL) W.2.intervals (F.domain W)
      fun q ↦ F.insertion W q 0 := fun v q hq _ ↦ by
  simpa only [Scales.adLatticeForms_zero] using hF.insertion_gauge W hW v q 0 hq

/-- **The insertions of a family of groups of a dressed loop**, at the outer variables `0` ([WL]
`def:dressed-loop`(iii)): for a finite family `𝔅` of groups of the form, the insertions
`q ↦ Y_W(q, 0)` on the dependence sets `X^+_W`, covariant on the gauge invariant domains of the
form (`eq:covariance-law`).  It is the family which the expansion of a word reads
(`lem:word-expansion`). -/
@[simps]
def insertionFamily (hF : F.IsDressed π c b a hG) (h𝔅 : ∀ W ∈ 𝔅, W ∈ F.groups) :
    CovariantInsertionFamily ℂ γ (fun i ↦ (π i).toGL)
      (fun W : TermGroup C γ t.label.ord_le ↦ W.2.intervals) 𝔅 where
  X W := W.2.dependenceSet (8 * C.M)
  D W := F.domain W
  Y W q := F.insertion W q 0
  isCovariant W hW := hF.isCovariantInsertion (h𝔅 W hW)
  isGaugeInvariant W hW := hF.isGaugeInvariant_domain W (h𝔅 W hW)

end DressedLoopForm.IsDressed

/-! ### Analyticity along the moved pairs -/

namespace FullDressedLoopForm.IsFullyDressed

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier] {m : ℕ} [NeZero m] {ι : Type*}
  [Fintype ι] {F : FullDressedLoopForm t γ (d := d)} {bs : ℕ → DressedLoopBounds}
  {𝔅 : Finset (TermGroup C γ t.label.ord_le)} {H : LocalisationField G C.size m ι} {η : ℂ}
  {U : GField G C.size} {B : Form1 N m} {r : ℝ}

/-- **The insertion of a group is analytic along the moved pairs near a real configuration** ([WL]
`def:dressed-loop`(iii), `eq:production-space`): let `(U, o)` be a real configuration of the step
`j = j(W)` at which the group `W` was made.  If the moved pairs on `X^+_W` over `U`, for the
parameters `‖s‖ < r`, lie in `𝒮_j(U)|_{X^+_W}`, then they lie in the domain of the insertion, and
`s ↦ Y_W(e^{iη𝐇(s, B)}U, J; o)` is analytic there. -/
theorem analyticOnMovedPairs_insertion (hF : F.IsFullyDressed π c bs a hG)
    {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.groups)
    {o : (j : ℕ) → Form1 N (C.cellNum j)} (hU : (U, o) ∈ F.realConf (W.1 + 1))
    (hr : r ≤ H.paramRadius) (hB : ‖B‖ < H.fieldRadius) (hBmem : ∀ μ x, B μ x ∈ G.lieC)
    (hD : MapsTo (H.movedPair a hG η U B (W.2.dependenceSet (8 * C.M))) (ball 0 r)
      (W.productionNbhd c bs U)) :
    H.AnalyticOnMovedPairs a hG η U B r (F.domain W) fun q ↦ F.insertion W q o where
  mapsTo _ hs := hF.productionSpace_subset_domain W hW (_, o)
    (mem_productionSpace_of_mem_productionNbhd hU (hD hs))
  analyticOnNhd := (LocalisationField.AnalyticOnMovedPairs.of_holomorphicOn hr hB hBmem
    (hF.holomorphicOn_insertion W hW _ hU) hD).analyticOnNhd

/-- **The insertions of a family of groups are analytic along the moved pairs** ([WL]
`def:dressed-loop`(iii) and `lem:word-expansion`), if `(U, 0)` is a real configuration of the step
at which each member was made, and the moved pairs over `U` lie in the sets `𝒮_j(U)|_{X^+_W}` of
`eq:production-space` (`analyticOnMovedPairs_insertion`). -/
theorem analyticOnMovedPairs_insertionFamily (hF : F.IsFullyDressed π c bs a hG)
    (h𝔅 : ∀ W ∈ 𝔅, W ∈ F.groups) (hU : ∀ W ∈ 𝔅, (U, 0) ∈ F.realConf (W.1 + 1))
    (hr : r ≤ H.paramRadius) (hB : ‖B‖ < H.fieldRadius) (hBmem : ∀ μ x, B μ x ∈ G.lieC)
    (hD : ∀ W ∈ 𝔅, MapsTo (H.movedPair a hG η U B (W.2.dependenceSet (8 * C.M))) (ball 0 r)
      (W.productionNbhd c bs U)) :
    (hF.isDressed.insertionFamily h𝔅).AnalyticOnMovedPairs H a hG η U B r :=
  CovariantInsertionFamily.analyticOnMovedPairs_iff.2 fun W hW ↦
    hF.analyticOnMovedPairs_insertion (h𝔅 W hW) (hU W hW) hr hB hBmem (hD W hW)

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- On the term without large-field regions, a real configuration of the step `k` is one of the
step `j(W) ≤ k` at which a group `W` was made ([WL] `lem:background-averages`). -/
theorem realConf_subset_realConf_made (hF : F.IsFullyDressed π c bs a hG)
    (hℓ : t.label.NoLargeFields) (W : TermGroup C γ t.label.ord_le) :
    F.realConf k ⊆ F.realConf (W.1 + 1) :=
  hF.realConf_anti hℓ _ _ W.1.2 le_rfl

/-- **The insertions of a fully dressed loop form a covariant analytic family** ([WL]
`def:dressed-loop`(iii), `eq:covariance-law`; the factors of the words in `lem:word-expansion`):
let `𝔅` be a finite family of groups of a form of the strong class on the term without large-field
regions, `(U, 0)` a real configuration of the step `k`, `‖B‖ < ε` a field with values in `𝔤^c` and
`r` at most the radius of the parameters.  If the moved pairs over `U`, for `‖s‖ < r`, lie in the
sets `𝒮_{j(W)}(U)|_{X^+_W}` of `eq:production-space`, there is a covariant family of insertions of
`𝔅` which has the dependence sets `X^+_W`, the domains of the form and the insertions
`q ↦ Y_W(q, 0)`, and is analytic along the moved pairs.  The family is
`DressedLoopForm.IsDressed.insertionFamily`.

In [WL] the membership of the moved pairs follows from `eq:expansion-condition`; here it is a
hypothesis. -/
theorem exists_analyticInsertionFamily (hF : F.IsFullyDressed π c bs a hG)
    (hℓ : t.label.NoLargeFields) (h𝔅 : ∀ W ∈ 𝔅, W ∈ F.groups) (hU : (U, 0) ∈ F.realConf k)
    (hr : r ≤ H.paramRadius) (hB : ‖B‖ < H.fieldRadius) (hBmem : ∀ μ x, B μ x ∈ G.lieC)
    (hD : ∀ W ∈ 𝔅, MapsTo (H.movedPair a hG η U B (W.2.dependenceSet (8 * C.M))) (ball 0 r)
      (W.productionNbhd c bs U)) :
    ∃ ℐ : CovariantInsertionFamily ℂ γ (fun i ↦ (π i).toGL)
        (fun W : TermGroup C γ t.label.ord_le ↦ W.2.intervals) 𝔅,
      (∀ W, ℐ.X W = W.2.dependenceSet (8 * C.M)) ∧
      (∀ W, HEq (ℐ.D W) (F.domain W)) ∧
      (∀ W, HEq (ℐ.Y W) (fun q ↦ F.insertion W q 0)) ∧
      ℐ.AnalyticOnMovedPairs H a hG η U B r ∧
      ∀ W ∈ 𝔅, ∀ s, ℐ.Y W (H.movedPair a hG η U B (ℐ.X W) s) =
        F.insertion W (H.movedPair a hG η U B (W.2.dependenceSet (8 * C.M)) s) 0 :=
  ⟨hF.isDressed.insertionFamily h𝔅, fun _ ↦ rfl, fun _ ↦ HEq.rfl, fun _ ↦ HEq.rfl,
    hF.analyticOnMovedPairs_insertionFamily h𝔅
      (fun W _ ↦ hF.realConf_subset_realConf_made hℓ W hU) hr hB hBmem hD,
    fun _ _ _ ↦ rfl⟩

end FullDressedLoopForm.IsFullyDressed

end CoreLean.WilsonLoop
