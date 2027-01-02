module

public import CoreLean.WilsonLoop.Proof.ShiftedCollection
public import CoreLean.WilsonLoop.Proof.TwoRunTerms
public import CoreLean.WilsonLoop.Core.LabelShift

/-!
# Uncollected domains of matched terms

In the comparison of the constants in Supplement `prop:two-run-stopping`
(`eq:stopped-density`), removing the flat values involves the surviving domains of
Core `def:density`(iii). At shared positive orders these domains correspond under the
lift of the grids. The two readings on corresponding domains can differ. Order 1
of run B (the extra step at shared scale 0) has no counterpart in these sums and
is outside the comparison.

## Main results

* `Label.AgreeShifted.isCollected_succ_iff` transports the collection test of Core
  `def:collection`, including collection orders beyond the stopping order.
* `TermAction.mem_rDomains_succ_iff` also transports connectedness and containment in
  the shrunken region. It takes `IsCollection` hypotheses on the two term actions, supplied
  for density terms by their `collection` fields.
* `TermAction.rDomains_succ_eq_map` identifies the two finite sets.
  `Label.AgreeShifted.sum_rDomains_succ_sub` writes the difference of sums as a sum of
  differences of paired readings. `StoppingTerms.Matching.sum_rDomains_succ_sub` applies
  this to matched terms as in [WL] `lem:matched-decomposition`.

## Implementation notes

The collection order equality is assumed here (expected from [WL]
`lem:shared-parameters`(i) via `CubeSystem.IsShift.collectScale_succ`). The collection
test reads `Ω` at order at least two, even for a domain of order zero. Containment
in the shrunken region reads `Λ` at the original order, so it uses a positive shared
order as in Supplement `def:matched-terms` and `lem:matched-terms`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

/-- Blocking by odd cubes preserves and reflects disjointness, as needed for the
intersection test in Core `def:collection`. -/
theorem disjoint_blockPreimage_iff {m n s : ℕ} [NeZero n] (h : s * m = n) (hs : Odd s)
    {X Y : Finset (Site m)} :
    Disjoint (blockPreimage s n X) (blockPreimage s n Y) ↔ Disjoint X Y := by
  rw [disjoint_iff_inter_eq_empty, ← blockPreimage_inter, blockPreimage_eq_empty h hs,
    disjoint_iff_inter_eq_empty]

/-- A domain in Core `def:density`(iii) remains a domain, and conversely, under
transport of its cube indices along equality of the grid numbers. -/
theorem Cubes.mem_domains_map_castEquiv {m m' : ℕ} [NeZero m] [NeZero m']
    (e : m = m') (X : Finset (Fin 4 → ZMod m)) :
    X.map (Site.castEquiv e).toEmbedding ∈ Cubes.domains m' ↔ X ∈ Cubes.domains m := by
  subst e
  simp

variable {C C' : CubeSystem} {n j : ℕ}

section

variable {N N' : ℕ} {P P' : Type*}
  {ℓ : Label C n} {ℓ' : Label C' (n + 1)}

/-- The sites of the contraction in Core `def:collection` lift by block preimage.
The destination order in run B can be given by a separate expression, as when
the two sets of radii determine the collection orders independently. -/
theorem CubeSystem.IsShift.unionSites_contractTo_map (hC : C.IsShift C') {m m' : ℕ}
    (hm : m' = m + 1) (hjm : j ≤ m) (hjm' : j + 1 ≤ m')
    (hk : m ≤ C.k) (hk' : m' ≤ C'.k) (X : Finset (C.pi j (hjm.trans hk)).Idx) :
    (C'.pi m' hk').unionSites (C'.contractTo (hjm'.trans hk') hjm' hk'
      (X.map (hC.isLift_pi (hjm.trans hk) (hjm'.trans hk')).cubeEquiv.toEmbedding)) =
      blockPreimage C.L C'.size ((C.pi m hk).unionSites
        (C.contractTo (hjm.trans hk) hjm hk X)) := by
  subst m'
  rw [hC.contractTo_map hjm hk hk', (hC.isLift_pi hk hk').unionSites_map]

/-- For collection orders within the labels, the contracted sites of Core
`def:collection` correspond by blocking. The shift of the collection orders is
assumed here (expected from [WL] `lem:shared-parameters`(i)). -/
theorem CubeSystem.IsShift.collectSites_map {n' : ℕ} {ℓ' : Label C' n'}
    (hC : C.IsShift C') {R R' : CollectionRadii}
    (hm : R'.collectScale C' (j + 1) = R.collectScale C j + 1)
    (hn : R.collectScale C j ≤ n) (hn' : R'.collectScale C' (j + 1) ≤ n')
    (hj : j ≤ C.k) (hj' : j + 1 ≤ C'.k) (X : Finset (C.pi j hj).Idx) :
    ℓ'.collectSites R' hn' (X.map (hC.isLift_pi hj hj').cubeEquiv.toEmbedding) =
      blockPreimage C.L C'.size (ℓ.collectSites R hn X) :=
  hC.unionSites_contractTo_map hm (R.self_le_collectScale C j)
    (R'.self_le_collectScale C' (j + 1)) (hn.trans ℓ.ord_le) (hn'.trans ℓ'.ord_le) X

/-- Matched labels agree on collection in the sense of Core `def:collection`.
The shift of the collection orders is assumed here (expected from [WL]
`lem:shared-parameters`(i)). This covers both cases of Supplement
`prop:two-run-stopping`, according as the collection order has been reached or not. -/
theorem Label.AgreeShifted.isCollected_succ_iff
    (h : ℓ.AgreeShifted ℓ') (hC : C.IsShift C') {R R' : CollectionRadii}
    (hm : R'.collectScale C' (j + 1) = R.collectScale C j + 1)
    (hj : j ≤ C.k) (hj' : j + 1 ≤ C'.k) (X : Finset (C.pi j hj).Idx) :
    ℓ'.IsCollected R' (j + 1) hj' (X.map (hC.isLift_pi hj hj').cubeEquiv.toEmbedding) ↔
      ℓ.IsCollected R j hj X := by
  by_cases hn : R.collectScale C j ≤ n
  · have hn' : R'.collectScale C' (j + 1) ≤ n + 1 := hm.symm ▸ Nat.succ_le_succ hn
    have hpos : 1 ≤ R.collectScale C j := (Nat.succ_pos _).trans (R.le_collectScale j)
    rw [Label.IsCollected, Label.IsCollected, exists_prop_of_true hn',
      exists_prop_of_true hn, hC.collectSites_map (ℓ := ℓ) (ℓ' := ℓ') hm hn hn' hj hj',
      hm, h.Ω_succ _ hpos, disjoint_blockPreimage_iff hC.size_eq.symm C.odd_L]
  · have hn' : n + 1 < R'.collectScale C' (j + 1) := by
      rw [hm]
      exact Nat.succ_lt_succ (lt_of_not_ge hn)
    exact iff_of_false (Label.not_isCollected_of_lt hn')
      (Label.not_isCollected_of_lt (lt_of_not_ge hn))

/-- At a positive shared order the shrunken region of Core `def:density`(iii)
lifts in the grid of the label (Supplement `lem:matched-terms`). -/
theorem Label.AgreeShifted.innerΛ_succ (h : ℓ.AgreeShifted ℓ') (hC : C.IsShift C')
    (h1 : 1 ≤ j) (hj : j ≤ C.k) (hj' : j + 1 ≤ C'.k) :
    ℓ'.innerΛ (j + 1) hj' = blockPreimage C.L C'.size (ℓ.innerΛ j hj) := by
  rw [Label.innerΛ, Label.innerΛ, h.Λ_succ j h1, (hC.isLift_r hj hj').shrinkSites_blockPreimage]

/-- At every positive shared order a domain contributes to the `𝐑`-part of run B
iff the corresponding domain contributes in run A (Core `def:density`(iii),
Supplement `eq:stopped-density`). The shift of the collection orders is assumed
here (expected from [WL] `lem:shared-parameters`(i)). -/
theorem TermAction.mem_rDomains_succ_iff
    {T : TermAction N C P} {T' : TermAction N' C' P'}
    (h : ℓ.AgreeShifted ℓ') (hC : C.IsShift C') {R R' : CollectionRadii}
    (hT : T.IsCollection ℓ R) (hT' : T'.IsCollection ℓ' R') (i : Fin n)
    (hm : R'.collectScale C' (i.succ.val + 1) = R.collectScale C (i + 1) + 1)
    (X : Finset (C.pi (i + 1) (ℓ.succ_le_k i)).Idx) :
    X.map (hC.isLift_pi (ℓ.succ_le_k i) (ℓ'.succ_le_k i.succ)).cubeEquiv.toEmbedding ∈
        T'.rDomains ℓ' i.succ ↔ X ∈ T.rDomains ℓ i := by
  classical
  have hπ := hC.isLift_pi (ℓ.succ_le_k i) (ℓ'.succ_le_k i.succ)
  rw [T'.rDomains_eq hT', T.rDomains_eq hT, mem_filter, mem_filter]
  dsimp only [Fin.val_succ] at hm ⊢
  rw [Cubes.mem_domains_map_castEquiv hπ.num_eq.symm, hπ.unionSites_map,
    h.innerΛ_succ hC (Nat.succ_pos i.val) (ℓ.succ_le_k i) (ℓ'.succ_le_k i.succ),
    hC.blockPreimage_subset_blockPreimage_iff, h.isCollected_succ_iff hC hm]

/-- The entire set of domains of the `𝐑`-part at a positive shared order lifts by
the cube equivalence (Core `def:density`(iii), Supplement `lem:matched-terms`).
The shift of the collection orders is assumed here (expected from [WL]
`lem:shared-parameters`(i)). -/
theorem TermAction.rDomains_succ_eq_map
    {T : TermAction N C P} {T' : TermAction N' C' P'}
    (h : ℓ.AgreeShifted ℓ') (hC : C.IsShift C') {R R' : CollectionRadii}
    (hT : T.IsCollection ℓ R) (hT' : T'.IsCollection ℓ' R') (i : Fin n)
    (hm : R'.collectScale C' (i.succ.val + 1) = R.collectScale C (i + 1) + 1) :
    T'.rDomains ℓ' i.succ = (T.rDomains ℓ i).map
      (hC.isLift_pi (ℓ.succ_le_k i) (ℓ'.succ_le_k i.succ)).cubeEquiv.finsetCongr.toEmbedding := by
  ext Y
  obtain ⟨X, rfl⟩ := (hC.isLift_pi (ℓ.succ_le_k i)
    (ℓ'.succ_le_k i.succ)).cubeEquiv.finsetCongr.surjective Y
  rw [mem_map_equiv, Equiv.symm_apply_apply]
  exact TermAction.mem_rDomains_succ_iff h hC hT hT' i hm X

/-- Reindex the surviving domains in Supplement `prop:two-run-stopping` at a positive shared
order for labels agreeing as in `lem:matched-terms`. The readings are arbitrary. The shift
of collection orders is assumed here (expected from [WL] `lem:shared-parameters`(i)). -/
theorem Label.AgreeShifted.sum_rDomains_succ_sub
    {T : TermAction N C P} {T' : TermAction N' C' P'}
    (h : ℓ.AgreeShifted ℓ') (hC : C.IsShift C') {R R' : CollectionRadii}
    (hT : T.IsCollection ℓ R) (hT' : T'.IsCollection ℓ' R') (i : Fin n)
    (hm : R'.collectScale C' (i.succ.val + 1) = R.collectScale C (i + 1) + 1)
    {E : Type*} [AddCommGroup E]
    (f : Finset (C.pi (i + 1) (ℓ.succ_le_k i)).Idx → E)
    (g : Finset (C'.pi (i.succ.val + 1) (ℓ'.succ_le_k i.succ)).Idx → E) :
    (∑ Y ∈ T'.rDomains ℓ' i.succ, g Y) - (∑ X ∈ T.rDomains ℓ i, f X) =
      ∑ X ∈ T.rDomains ℓ i,
        (g (X.map (hC.isLift_pi (ℓ.succ_le_k i) (ℓ'.succ_le_k i.succ)).cubeEquiv.toEmbedding) -
          f X) := by
  rw [TermAction.rDomains_succ_eq_map h hC hT hT' i hm, sum_map, sum_sub_distrib]
  simp only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]

end

/-- The surviving domains of a matched pair ([WL] `lem:matched-decomposition`)
can be reindexed in the comparison of the flat values in Supplement
`prop:two-run-stopping`. The readings `f` and `g` are arbitrary. The shift of the collection
orders is assumed here (expected from [WL] `lem:shared-parameters`(i)). -/
theorem StoppingTerms.Matching.sum_rDomains_succ_sub
    {W W' : ℂ} {L N N' : ℕ} {A : StoppingTerms W L n} {B : StoppingTerms W' L (n + 1)}
    (M : A.Matching B) (hC : A.cubeSystem.IsShift B.cubeSystem) (a : A.expansion.Index)
    {P P' : Type*} {T : TermAction N A.cubeSystem P} {T' : TermAction N' B.cubeSystem P'}
    {R R' : CollectionRadii} (hT : T.IsCollection (A.label a) R)
    (hT' : T'.IsCollection (B.label (M a)) R') (i : Fin n)
    (hm : R'.collectScale B.cubeSystem (i.succ.val + 1) =
      R.collectScale A.cubeSystem (i + 1) + 1)
    {E : Type*} [AddCommGroup E]
    (f : Finset (A.cubeSystem.pi (i + 1) ((A.label a).succ_le_k i)).Idx → E)
    (g : Finset (B.cubeSystem.pi (i.succ.val + 1) ((B.label (M a)).succ_le_k i.succ)).Idx → E) :
    (∑ Y ∈ T'.rDomains (B.label (M a)) i.succ, g Y) -
        (∑ X ∈ T.rDomains (A.label a) i, f X) =
      ∑ X ∈ T.rDomains (A.label a) i,
        (g (X.map (hC.isLift_pi ((A.label a).succ_le_k i)
          ((B.label (M a)).succ_le_k i.succ)).cubeEquiv.toEmbedding) - f X) :=
  (M.label_agree a).sum_rDomains_succ_sub hC hT hT' i hm f g

end CoreLean.WilsonLoop
