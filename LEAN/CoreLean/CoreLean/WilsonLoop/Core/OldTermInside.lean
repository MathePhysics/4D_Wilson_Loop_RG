module

public import CoreLean.WilsonLoop.Core.DensityTermIn
public import CoreLean.WilsonLoop.Core.SupportStep
public import CoreLean.WilsonLoop.Core.StepSupportSets

@[expose] public section

/-!
# The old terms with the centre in a collected domain lie in the support of the new term

Core, `prop:boundary-potentials-pairs` and the proof of `thm:step-density`. The potential of a domain `Y'` which is collected into the polymer `X` reads the old boundary and relic terms with
`X̂ ⊂ Y'`. Their blocks, their supports, the bonds of their boundary fields, and their anchors lie in the support `X^♮` of the new boundary term, and in the support `W` of the label.

* `HistoryTests.BoundaryChangeStep.oldTerm_site_mem`: the blocks.
* `HistoryTests.BoundaryChangeStep.oldSupport_reach`: the bonds of the boundary fields.
* `HistoryTests.BoundaryChangeStep.oldTerm_isInside`: the sets of the term lie in the sets of the arguments.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {hj : n + 1 ≤ S.seqDom.k}
  {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C} {lam : ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom))}
  {i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics}}

namespace HistoryTests.BoundaryChangeStep

/-- **The set of an old term with `X̂ ⊂ Y'`**, with the cubes of `π_n` which meet it, lies in the domain `X` of the new term, if `Y'` is collected into `X`; and the region of the large fields grows. -/
theorem oldTerm_domain_mem (h : t.IsDensityTerm c Dc Sp)
    (hi : i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)) {Y' : Finset (stepGrid S.seqDom (Nat.le_of_succ_le hj)).Idx}
    (hhat : (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).hat ⊆ Y') {X : Finset (C.pi (n + 1) hk).Idx}
    (hY : CubeGrid.activityCentre (stepGrid S.seqDom (Nat.le_of_succ_le hj)) (stepGrid S.seqDom hj) Y' ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)) :
    t.label.Z (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1 ⊆ (t.label.step σ S.hLR).Z (n + 1) ∧
      ∀ u ∈ (C.pi (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1 ((Nat.lt_succ_iff.1 (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1.2).trans hk.le)).unionSites (enlargeIter (t.oldFamily (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).width (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).2),
        ∀ v, (C.pi n hk.le).cubeOf v = (C.pi n hk.le).cubeOf u → v ∈ (C.pi (n + 1) hk).unionSites X := by
  obtain ⟨-, hw, -⟩ := h.oldFamily_facts hi
  have hjn : ((t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1 : ℕ) ≤ n := Nat.lt_succ_iff.1 (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1.2
  refine ⟨?_, fun u hu v hv => ?_⟩
  · refine Finset.Subset.trans ?_ ((t.label.step σ S.hLR).Z_mono (hjn.trans (Nat.le_succ n)))
    intro z hz
    refine Finset.mem_compl.2 fun hz' => Finset.mem_compl.1 hz ?_
    rwa [Label.step_Λ_of_ne σ S.hLR (Nat.ne_of_lt (Nat.lt_succ_of_le hjn))] at hz'
  · -- a site of the domain of the term within `w` layers of the site `u`
    obtain ⟨b, hb, hbu⟩ := Cubes.mem_enlargeIter.1 (CubeGrid.mem_unionSites.1 hu)
    obtain ⟨u', hu', huu⟩ := (C.pi _ (hjn.trans hk.le)).exists_cubeOf_eq_dinf_le hbu.symm
    have hdvd := C.pi_side_dvd_pi_of_le hjn hk.le
    have hnear : Cubes.Near 3 ((C.pi n hk.le).cubeOf v) ((C.pi n hk.le).cubeOf u') := by
      rw [hv]
      exact CubeGrid.near_of_dinf_le (huu.trans (Nat.mul_le_mul hw (Nat.le_of_dvd (C.pi n hk.le).side_pos hdvd)))
    obtain ⟨u'', hu'', hvu⟩ := (C.pi n hk.le).exists_cubeOf_eq_dinf_le hnear
    have hmem : (stepGrid S.seqDom (Nat.le_of_succ_le hj)).cubeOf (u''.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ Y' := by
      rw [cubeOf_stepGrid (D := (t.label.step σ S.hLR).toDomainSeq) hk.le, hu'']
      refine hhat (CubeGrid.mem_cover.2 ⟨b, hb, ?_⟩)
      rw [← hu']
      exact CubeGrid.parent_cubeOf hdvd u'
    have h6 := cast_mem_unionSites_of_dinf (S := S) (hj := hj) hY (x := v.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) hmem (by
      rw [dinf_cast]
      exact hvu)
    rwa [Site.cast_cast_symm] at h6

/-- **The blocks of an old term with `X̂ ⊂ Y'` lie in the support of the new term `X`**, if `Y'` is collected into `X`. -/
theorem oldTerm_site_mem (h : t.IsDensityTerm c Dc Sp) (hL : 33 ≤ C.L) (hM : 8 ≤ C.M)
    (hi : i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)) {Y' : Finset (stepGrid S.seqDom (Nat.le_of_succ_le hj)).Idx}
    (hhat : (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).hat ⊆ Y') {X : Finset (C.pi (n + 1) hk).Idx}
    (hY : CubeGrid.activityCentre (stepGrid S.seqDom (Nat.le_of_succ_le hj)) (stepGrid S.seqDom hj) Y' ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)) {x : Site C.size}
    (hx : (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 : Site (SequenceAverages.N0 S.seqDom)) ∈
      blockSet (oldSeq S.seqDom n) (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) lam Ωb i).𝔅) :
    x ∈ (t.label.step σ S.hLR).boundarySupport (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X := by
  obtain ⟨y, hy, hyp⟩ := hx
  obtain ⟨y, rfl⟩ := exists_cast_eq (t.label.step σ S.hLR).toDomainSeq y
  have h1 := (CoreTerm.mem_oldTerm_support (c := c) (lam := lam) (Ωb := Ωb) y).1 hy
  have h2 : x ∈ (t.label.step σ S.hLR).toDomainSeq.blockHull n {y} := DomainSeq.mem_blockHull_of_mem_Δy _ (Finset.mem_singleton_self y) hyp
    (mem_determiningBlockOfFine (oldSeq S.seqDom n) (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0))
  obtain ⟨y₁, e₁, h3⟩ := DomainSeq.cubeOf_eq_of_mem_blockHull hk.le h2
  obtain rfl := Finset.mem_singleton.1 e₁
  obtain ⟨y₂, e₂, h4⟩ := DomainSeq.dinf_le_of_mem_blockHull h2
  obtain rfl := Finset.mem_singleton.1 e₂
  obtain ⟨-, hw, hr, -, hs⟩ := h.oldFamily_facts hi
  have hjn : ((t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1 : ℕ) ≤ n :=
    Nat.lt_succ_iff.1 (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1.2
  have h5 := h1.1
  rw [hs] at h5
  obtain ⟨h6, h7⟩ := oldTerm_domain_mem h hi hhat hY
  exact Label.mem_boundarySupport_of_old (ℓ := t.label) (ℓ' := t.label.step σ S.hLR) (n := n) hk le_rfl hL hM (fun _ hr => hr) hjn h6 hw hr h7 h5 h3 h4

/-- **The support of an old term with `X̂ ⊂ Y'` lies in the support of the new term**, and two of its sites within the distance `a_n` lie in one of the sets in which the new term reads the
boundary field. -/
theorem oldSupport_reach (h : t.IsDensityTerm c Dc Sp) (hL : 33 ≤ C.L) (hM : 8 ≤ C.M)
    (hi : i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj)) {Y' : Finset (stepGrid S.seqDom (Nat.le_of_succ_le hj)).Idx}
    (hhat : (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).hat ⊆ Y') {X : Finset (C.pi (n + 1) hk).Idx}
    (hY : CubeGrid.activityCentre (stepGrid S.seqDom (Nat.le_of_succ_le hj)) (stepGrid S.seqDom hj) Y' ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)) {x y : Site C.size}
    (hx : x ∈ t.oldSupport (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i) (hy : y ∈ t.oldSupport (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i)
    (hxy : dinf x y ≤ C.L ^ n) : ∃ A ∈ (t.label.step σ S.hLR).boundaryFieldReach (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X, x ∈ A ∧ y ∈ A := by
  obtain ⟨-, hw, hr, -, hs⟩ := h.oldFamily_facts hi
  obtain ⟨h6, h7⟩ := oldTerm_domain_mem h hi hhat hY
  rw [hs] at hx hy
  exact Label.exists_reach_of_old_pair (ℓ := t.label) (ℓ' := t.label.step σ S.hLR) (n := n) hk le_rfl hL hM (fun _ hr => hr)
    (Nat.lt_succ_iff.1 (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1.2) h6 hw hr h7 hx hy hxy

/-- **The regions on whose pending variables an old term with `X̂ ⊂ Y'` may depend are near the domain `X` of the new term.** -/
theorem oldRegions_subset (h : t.IsDensityTerm c Dc Sp) (hi : i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj))
    {Y' : Finset (stepGrid S.seqDom (Nat.le_of_succ_le hj)).Idx} (hhat : (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).hat ⊆ Y') {X : Finset (C.pi (n + 1) hk).Idx}
    (hY : CubeGrid.activityCentre (stepGrid S.seqDom (Nat.le_of_succ_le hj)) (stepGrid S.seqDom hj) Y' ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)) :
    t.oldRegions (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i ⊆ (t.label.step σ S.hLR).nearRelics (n + 1) ((C.pi (n + 1) hk).unionSites X) := by
  intro q hq
  have hjn : ((t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1 : ℕ) ≤ n :=
    Nat.lt_succ_iff.1 (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1.2
  have hS := (oldTerm_domain_mem h hi hhat hY).2
  refine t.label.nearRelics_subset (ℓ' := t.label.step σ S.hLR) (fun _ hr => hr) (hjn.trans (Nat.le_succ n)) (S := (C.pi (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1
    ((Nat.lt_succ_iff.1 (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1.2).trans hk.le)).unionSites
      (enlargeIter (t.oldFamily (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).width (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).2))
    (fun u hu => hS u hu u rfl) ?_
  rcases i with i | m
  · exact hq
  · obtain rfl := Finset.mem_singleton.1 hq
    have hx' := (C.pi m.1.1 (t.label.relic_scale_le_k m.2)).centre_mem_sites (t.relicTerm m.1 m.2).cube
    refine t.label.mem_nearRelics_of_mem m.2 le_rfl ?_ (CubeSystem.subset_relicPlus (t.label.relic_box m.1 m.2) (CubeGrid.mem_inner.1 (h.relic_cube m.1 m.2).1 hx'))
    exact CubeGrid.mem_unionSites.2 (Cubes.subset_enlargeIter _ _ (Finset.mem_singleton.2 (CubeGrid.mem_sites.1 hx')))

/-- **The sets of an old term with `X̂ ⊂ Y'` lie in the sets of the arguments of the new term `X`** (`OldTerm.IsInside`): these contain the sites of `X^♮ ∩ W`, the bonds of the old
boundary fields with both ends in one of the sets in which the new term reads the boundary field, and the anchors of the regions near `X`. -/
theorem oldTerm_isInside (h : t.IsDensityTerm c Dc Sp) (hL : 33 ≤ C.L) (hM : 8 ≤ C.M)
    (hT : oldSeq S.seqDom n = t.label.toDomainSeq.toSeqDom) (hi : i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj))
    (hAn : (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) lam Ωb i).An ⊆
      (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) lam Ωb i).B.support (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) lam Ωb i).X)
    {Y' : Finset (stepGrid S.seqDom (Nat.le_of_succ_le hj)).Idx}
    (hhat : (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).hat ⊆ Y') {X : Finset (C.pi (n + 1) hk).Idx}
    (hY : CubeGrid.activityCentre (stepGrid S.seqDom (Nat.le_of_succ_le hj)) (stepGrid S.seqDom hj) Y' ⊆ (X : Finset (stepGrid S.seqDom hj).Idx))
    {Y₀ D₀ An : Finset (Site (SequenceAverages.N0 S.seqDom))} {Rb : Fin (n + 1) → Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom))}
    (hYD : ∀ x : Site C.size, x ∈ (t.label.step σ S.hLR).boundarySupport (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X → x ∈ t.label.support →
      x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 ∈ Y₀ ∧ x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 ∈ D₀)
    (hRb : ∀ (l : Fin (n + 1)) μ (x : Site C.size), (μ, x) ∈ t.formation.boundaryBonds (l + 1) →
      (∃ A ∈ (t.label.step σ S.hLR).boundaryFieldReach (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X, x ∈ A ∧ x + C.L ^ (l : ℕ) • unit _ μ ∈ A) →
        (μ, x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ Rb l)
    (hAn' : ∀ q ∈ (t.label.step σ S.hLR).nearRelics (n + 1) ((C.pi (n + 1) hk).unionSites X), ∀ y ∈ C.relicAnchors q, y ∈ (t.label.step σ S.hLR).boundarySupport (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X → y ∈ t.label.support →
      y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 ∈ An) :
    (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) lam Ωb i).IsInside
      ((Nat.lt_succ_iff.1 (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1.2).trans (Nat.le_succ n)) Y₀ D₀ Rb An := by
  have hsup : ∀ x : Site C.size, x ∈ t.oldSupport (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i ∩ t.label.support →
      x ∈ (t.label.step σ S.hLR).boundarySupport (n + 1) hk 0 (C.R (n + 1) / 8 + 1) X := fun x hx =>
    oldTerm_site_mem (lam := lam) (Ωb := Ωb) h hL hM hi hhat hY (CoreTerm.oldTerm_support_blocks (hn1 := hj) (c := c) (lam := lam) (Ωb := Ωb) _
      ((CoreTerm.mem_oldTerm_support (c := c) (lam := lam) (Ωb := Ωb) x).2 (Finset.mem_inter.1 hx)))
  constructor
  · intro y hy
    obtain ⟨x, rfl⟩ := exists_cast_eq (t.label.step σ S.hLR).toDomainSeq y
    exact (hYD x (oldTerm_site_mem h hL hM hi hhat hY hy) (CoreTerm.oldTerm_blocks_subset (hn1 := hj) hT hy)).2
  · intro y hy
    obtain ⟨x, rfl⟩ := exists_cast_eq (t.label.step σ S.hLR).toDomainSeq y
    have h1 := (CoreTerm.mem_oldTerm_support (c := c) (lam := lam) (Ωb := Ωb) x).1 hy
    exact (hYD x (hsup x (Finset.mem_inter.2 h1)) h1.2).1
  · intro l μ y hy
    obtain ⟨x, rfl⟩ := exists_cast_eq (t.label.step σ S.hLR).toDomainSeq y
    obtain ⟨h1, h2, h3⟩ := (CoreTerm.mem_oldTerm_bonds (hn1 := hj)).1 hy
    have hl : (l : ℕ) ≤ n := l.2.le.trans (Nat.lt_succ_iff.1 (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1.2)
    refine hRb ⟨l, Nat.lt_succ_of_le hl⟩ μ x h1 (oldSupport_reach h hL hM hi hhat hY (Finset.mem_inter.1 h2).1 (Finset.mem_inter.1 h3).1
      ((dinf_add_nsmul_unit_le x _ μ).trans (Nat.pow_le_pow_right C.L_pos ?_)))
    exact (Nat.add_sub_cancel (l : ℕ) 1).trans_le hl
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.1 hx
    obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.1 hx1
    have h1 := (CoreTerm.mem_oldTerm_support (c := c) (lam := lam) (Ωb := Ωb) x).1 (hAn hy)
    exact hAn' q (oldRegions_subset h hi hhat hY hq) x hxq (hsup x (Finset.mem_inter.2 h1)) hx2

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
