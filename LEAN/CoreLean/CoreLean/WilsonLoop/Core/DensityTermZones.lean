module

public import CoreLean.WilsonLoop.Core.StepTermZones
public import CoreLean.WilsonLoop.Core.OldTermInside
public import CoreLean.WilsonLoop.Core.DensityTermGood
public import CoreLean.WilsonLoop.Core.StepPending

@[expose] public section

/-!
# The old terms collected into a new term, and the sets of its arguments

Core, `prop:boundary-potentials-pairs` and `thm:step-density`(iii). An old boundary or relic term with `X̂ ⊂ Y'`, `Y'` collected into `X`, reads its arguments in the sets which belong to the new
boundary term `X`: its blocks lie in `X^♮ ∩ W`, the sites which its blocks average in the set of the bounds of the gauge field, its margin in the margin of the new term, and the rotations
which are admissible for the new term are admissible for it, with a factor `4/7`.

* `CoreTerm.one_le_of_mem_bdSet`: there are old terms for `n ≥ 1` only.
* `Label.step_support`, `Label.step_supportPlus`: the supports of the label do not change in a step with `n ≥ 1`.
* `HistoryTests.BoundaryChangeStep.oldTerm_site_mem_termSet`, `.marginZone_subset`, `.oldTerm_block_fieldZone`, `.oldTerm_anchorRotations`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks

/-- The support of the label does not change in a step with `n ≥ 1`. -/
theorem Label.step_support {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (hn : 1 ≤ n) :
    (ℓ.step σ hLR).support = ℓ.support := by
  rw [(ℓ.step σ hLR).support_of_one_le (Nat.succ_pos n), ℓ.support_of_one_le hn, ℓ.step_Ω_of_ne σ hLR (by omega)]

/-- The set `W⁺` of the label does not change in a step with `n ≥ 1`. -/
theorem Label.step_supportPlus {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (hn : 1 ≤ n) :
    (ℓ.step σ hLR).supportPlus = ℓ.supportPlus := by
  unfold Label.supportPlus
  rw [dite_eq_left (show 1 ≤ n + 1 from Nat.succ_pos n), dite_eq_left hn, ℓ.step_Ω_of_ne σ hLR (by omega)]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}

/-- **There are old boundary and relic terms for `n ≥ 1` only.** -/
theorem CoreTerm.one_le_of_mem_bdSet {R₀ : ℕ} [NeZero R₀] {t : CoreTerm C G n} {D : DomainSeq C.toScales C.eM C.eM_le_mT R₀} {hn : n ≤ D.toSeqDom.k}
    {i : FinerIdx (S := D.toSeqDom) hn ⊕ {r // r ∈ t.label.relics}} (hi : i ∈ TermAction.bdSet t.label D hn) : 1 ≤ n := by
  rcases i with i | r
  · obtain ⟨j, -⟩ := CoreTerm.exists_of_mem_bdSet_inl hi
    exact Nat.one_le_iff_ne_zero.2 fun e => by subst e; exact j.elim0
  · obtain ⟨h1, h2⟩ := t.label.relic_scale r.1 r.2
    exact h1.trans h2

variable {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {hj : n + 1 ≤ S.seqDom.k}
  {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C} {lam : ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom))}
  {i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics}}

namespace HistoryTests.BoundaryChangeStep

/-- **The blocks of an old term with `X̂ ⊂ Y'` lie in `X^♮ ∩ W`.** -/
theorem oldTerm_site_mem_termSet (h : t.IsDensityTerm c Dc Sp) (hi : i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj))
    {Y' : Finset (stepGrid S.seqDom (Nat.le_of_succ_le hj)).Idx} (hhat : (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).hat ⊆ Y') {X : Finset (C.pi (n + 1) hk).Idx}
    (hY : CubeGrid.activityCentre (stepGrid S.seqDom (Nat.le_of_succ_le hj)) (stepGrid S.seqDom hj) Y' ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)) (hL : 33 ≤ C.L) (hM : 8 ≤ C.M)
    {x : Site C.size} (hx : (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 : Site (SequenceAverages.N0 S.seqDom)) ∈ blockSet (oldSeq S.seqDom n) (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) lam Ωb i).𝔅) : x ∈ S.termSet (C.R (n + 1) / 8 + 1) X := by
  refine Finset.mem_inter.2 ⟨oldTerm_site_mem h hL hM hi hhat hY hx, ?_⟩
  rw [Label.step_support σ S.hLR (CoreTerm.one_le_of_mem_bdSet hi)]
  exact CoreTerm.oldTerm_blocks_subset (hn1 := hj) S.oldSeq_seqDom_eq hx

/-- **The margin of an old term lies in the margin of the new term.** -/
theorem marginZone_subset (h : t.IsDensityTerm c Dc Sp) (hi : i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj))
    {Y' : Finset (stepGrid S.seqDom (Nat.le_of_succ_le hj)).Idx} (hhat : (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).hat ⊆ Y') {X : Finset (C.pi (n + 1) hk).Idx}
    (hY : CubeGrid.activityCentre (stepGrid S.seqDom (Nat.le_of_succ_le hj)) (stepGrid S.seqDom hj) Y' ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)) (hL : 33 ≤ C.L) (hM : 8 ≤ C.M) : t.marginZone (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i ⊆ S.newMargin (C.R (n + 1) / 8 + 1) X := by
  have hn := CoreTerm.one_le_of_mem_bdSet hi
  have hjn : ((t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1 : ℕ) ≤ n := Nat.lt_succ_iff.1 (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1.2
  rintro p ⟨⟨y, hy, hpy⟩, hp⟩
  refine ⟨⟨y, Scales.toTorus_mono (fun z hz => ?_) hy, hpy.trans ?_⟩, fun x hx => ?_⟩
  · obtain ⟨A, hA, h1, -⟩ := oldSupport_reach h hL hM hi hhat hY hz hz ((dinf_self z).trans_le (Nat.zero_le _))
    exact (t.label.step σ S.hLR).subset_boundarySupport_of_mem_boundaryFieldReach hA h1
  · have h1 := S.seqDom.sp_mono (hjn.trans (Nat.le_succ n))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by norm_num)
  · rw [Label.step_supportPlus σ S.hLR hn]
    exact hp x hx

/-- **The sites near a block of an old term lie in the set of the bounds of the gauge field**: those within `2a_l` of the centre of a block of the order `l ≥ 1` which lie in `Ω_{l-1}`. -/
theorem oldTerm_block_fieldZone (h : t.IsDensityTerm c Dc Sp) (hi : i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj))
    {Y' : Finset (stepGrid S.seqDom (Nat.le_of_succ_le hj)).Idx} (hhat : (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).hat ⊆ Y') {X : Finset (C.pi (n + 1) hk).Idx}
    (hY : CubeGrid.activityCentre (stepGrid S.seqDom (Nat.le_of_succ_le hj)) (stepGrid S.seqDom hj) Y' ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)) (hL : 33 ≤ C.L) (hM : 8 ≤ C.M)
    {q : BPt (oldSeq S.seqDom n)} (hq : q ∈ (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) lam Ωb i).𝔅) (hq1 : 1 ≤ q.val.1) {x : Site (SequenceAverages.N0 S.seqDom)}
    (hx : S.seqDom.ef x ∈ (oldSeq S.seqDom n).Ω (q.val.1 - 1)) (hd : dist (S.seqDom.ef x) q.val.2 ≤ 2 * sp S.seqDom.L S.seqDom.k q.val.1) : S.seqDom.ef x ∈ S.fieldZone (C.R (n + 1) / 8 + 1) X := by
  have hn := CoreTerm.one_le_of_mem_bdSet hi
  obtain ⟨y, hyB, hyq⟩ := hq
  obtain ⟨y, rfl⟩ := exists_cast_eq (t.label.step σ S.hLR).toDomainSeq y
  obtain ⟨x, rfl⟩ := exists_cast_eq (t.label.step σ S.hLR).toDomainSeq x
  have hqn : q.val.1 ≤ n := by
    by_contra h1
    have h2 := Δy_subset_Ω_of_det (oldSeq S.seqDom n) q hyq
    rw [oldSeq_Ω_gt S.seqDom (not_le.1 h1)] at h2
    exact h2
  have hyT := oldTerm_site_mem_termSet h hi hhat hY hL hM (lam := lam) (Ωb := Ωb) ⟨_, hyB, mem_determiningBlockOfFine (oldSeq S.seqDom n) _⟩
  have ha := SequenceAverages.a0_pos S.seqDom
  have hyΩ : S.seqDom.ef (y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ S.seqDom.Ω q.val.1 := by
    have h1 := Δy_subset_Ω_of_det (oldSeq S.seqDom n) q hyq
    rw [oldSeq_Ω_le S.seqDom hqn] at h1
    exact h1
  have hs : 0 < sp S.seqDom.L S.seqDom.k q.val.1 := Lattices.sp_pos S.seqDom.Lpos _
  have hxy : dist (S.seqDom.ef (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)) (S.seqDom.ef (y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)) ≤ 3 * sp S.seqDom.L S.seqDom.k q.val.1 := by
    have h1 := RetainedUnit.dist_le_of_mem_Δ ((oldSeq S.seqDom n).mem_Δy.1 hyq).1
    rw [dist_comm] at h1
    have h2 := dist_triangle (S.seqDom.ef (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)) q.val.2 (S.seqDom.ef (y.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0))
    exact h2.trans ((add_le_add hd h1).trans (by show 2 * sp S.seqDom.L S.seqDom.k q.val.1 + sp S.seqDom.L S.seqDom.k q.val.1 / 2 ≤ _; linarith only [hs]))
  refine ⟨mem_tilde_of_near S.seqDom (gridSide_pos S.seqDom S.seqDom.mM n) (Nat.pos_of_ne_zero (NeZero.ne (scaleCells S.seqDom n))) (by rw [mul_comm]; exact (scale_period S.seqDom hk.le).symm)
    (isCubeUnion_readZone hk.le _) (ef_mem_boundZone_iff.2 (Finset.mem_inter.1 hyT).1) (hxy.trans_lt ?_), ef_mem_labelSupport_iff.2 ?_⟩
  · have h1 : (8 : ℝ) ≤ ((S.seqDom.L ^ S.seqDom.mM : ℕ) : ℝ) := by exact_mod_cast hM
    have h2 := S.seqDom.sp_mono hqn
    have h3 := mul_le_mul_of_nonneg_right h1 (hs.le.trans h2)
    unfold gridSide
    linarith only [h2, h3, hs]
  · rw [oldSeq_Ω_le S.seqDom ((Nat.sub_le _ _).trans hqn)] at hx
    have hxΩ := (DomainSeq.ef_mem_toSeqDom_Ω (D := (t.label.step σ S.hLR).toDomainSeq)).1 hx
    have hyΩ' := (DomainSeq.ef_mem_toSeqDom_Ω (D := (t.label.step σ S.hLR).toDomainSeq)).1 hyΩ
    rw [Site.cast_cast_symm] at hxΩ hyΩ'
    rcases Nat.lt_or_ge q.val.1 2 with h2 | h2
    · have e1 : q.val.1 = 1 := by omega
      rw [e1] at hyΩ' hxy
      refine (t.label.step σ S.hLR).mem_support_of_dinf_le (Nat.succ_pos n) hyΩ' ?_
      rw [dist_ef_eq, dinf_cast] at hxy
      have e2 : sp S.seqDom.L S.seqDom.k 1 = (C.L : ℝ) * SequenceAverages.a0 S.seqDom := by
        show (C.L : ℝ) ^ 1 * _ = _
        rw [pow_one]
      rw [e2, ← mul_assoc] at hxy
      have h3 : ((dinf x y : ℕ) : ℝ) ≤ ((3 * C.L : ℕ) : ℝ) := by
        push_cast
        exact le_of_mul_le_mul_right hxy ha
      exact (Nat.cast_le.1 h3).trans (Nat.mul_le_mul_right _ (by omega : 3 ≤ C.M))
    · exact (t.label.step σ S.hLR).Ω_one_subset_support (Nat.succ_pos n) ((t.label.step σ S.hLR).toDomainSeq.Ω_anti (by omega) hxΩ)

/-- **The rotations which are admissible for the new term are admissible for an old one**, with the factor `4/7`. -/
theorem oldTerm_anchorRotations (h : t.IsDensityTerm c Dc Sp) (hi : i ∈ TermAction.bdSet t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj))
    {Y' : Finset (stepGrid S.seqDom (Nat.le_of_succ_le hj)).Idx} (hhat : (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).hat ⊆ Y') {X : Finset (C.pi (n + 1) hk).Idx}
    (hY : CubeGrid.activityCentre (stepGrid S.seqDom (Nat.le_of_succ_le hj)) (stepGrid S.seqDom hj) Y' ⊆ (X : Finset (stepGrid S.seqDom hj).Idx)) (hlam : lam = 7 / 8 ∨ lam = 1)
    {r : Site (SequenceAverages.N0 S.seqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hr : (fun x : Site C.size => r (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)) ∈ (t.label.step σ S.hLR).anchorRotations N (n + 1) ((C.pi (n + 1) hk).unionSites X)
      fun m => 1 * (C.anchorConst * c.collection.ρ₂ m) * 2⁻¹ ^ (n + 1 - m)) :
    ∀ q ∈ t.oldRegions (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i, ∀ y ∈ t.oldAnchors (t.label.step σ S.hLR).toDomainSeq q,
      AnchorBound (r y) (4 / 7 * (lam * (C.anchorConst * c.collection.ρ₂ q.1) * 2⁻¹ ^ ((t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) lam Ωb i).j - q.1))) := by
  intro q hq y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  have hjn : ((t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1 : ℕ) ≤ n := Nat.lt_succ_iff.1 (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1.2
  have hS := (oldTerm_domain_mem h hi hhat hY).2
  have hlam' : 7 / 8 ≤ lam := by rcases hlam with rfl | rfl <;> norm_num
  refine t.label.anchorRotations_old (ℓ' := t.label.step σ S.hLR) (fun _ hr => hr) hjn (S := (C.pi (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1
    ((Nat.lt_succ_iff.1 (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).1.2).trans hk.le)).unionSites (enlargeIter (t.oldFamily (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).width (t.action.bdIdx t.label (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) i).2))
    (fun u hu => hS u hu u rfl) (a := fun m => C.anchorConst * c.collection.ρ₂ m) (fun m => mul_nonneg C.anchorConst_pos.le (c.collection.ρ₂_pos m).le) hlam' le_rfl hr q ?_ x (Finset.mem_inter.1 hx).1
  rcases i with i | m
  · exact hq
  · obtain rfl := Finset.mem_singleton.1 hq
    have hx' := (C.pi m.1.1 (t.label.relic_scale_le_k m.2)).centre_mem_sites (t.relicTerm m.1 m.2).cube
    refine t.label.mem_nearRelics_of_mem m.2 le_rfl ?_ (CubeSystem.subset_relicPlus (t.label.relic_box m.1 m.2) (CubeGrid.mem_inner.1 (h.relic_cube m.1 m.2).1 hx'))
    exact CubeGrid.mem_unionSites.2 (Cubes.subset_enlargeIter _ _ (Finset.mem_singleton.2 (CubeGrid.mem_sites.1 hx')))

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
