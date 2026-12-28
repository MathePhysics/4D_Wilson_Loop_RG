module

public import CoreLean.WilsonLoop.Core.StepFamilies
public import CoreLean.WilsonLoop.Core.StepSupportSets
public import CoreLean.WilsonLoop.Core.StepZones

@[expose] public section

/-!
# The supports of the walks of a step lie in the support of the new boundary term and in the support of the label

Core, `def:component-weight`(iii) and the proof of `thm:step-density`. The potentials of the uncut walks read the gauge field on the supports `W(ι)` of the walks, which reach two
cubes of side `Ma_n` beyond the sets of the walks. For `n ≥ 1` these supports lie in `Ω_n`; for `n = 0` the walks lie within `3Ma₀` of `Ω₁`, and `5M ≤ LM`. The bounds of an argument
are asked on the zone of the sites in the support of the term, and this zone contains the supports of the walks.

* `toTorus_subset_readZone`, `toTorus_subset_zones`, `plaqIn_of_near_two`: the cells of the sites of a set which is read lie in the zone of the bounds, and the plaquettes at a site
  whose neighbours are read.
* `exists_dist_le_of_mem_walkZone`: the walks lie within `3Ma₀` of `Ω₁`; `Label.mem_support_of_dinf_walkZone`: the sites within `3M` of the walks lie in the support `W` of the label.
* `HistoryTests.BoundaryChangeStep.walkSupport_spec`: the supports of the walks lie in `Ω_n`, in `X^♮`, and in `W`.
* `HistoryTests.BoundaryChangeStep.isInteriorBond_of_mem_walkZone`: the bonds of a set `Y` of cubes which is collected into `X` are interior bonds of `X^♮ ∩ W` in the zone of the walks.
-/

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep GridMaps

/-! ### The zone of the bounds -/

section Zone

variable {C : CubeSystem} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales C.eM C.eM_le_mT R} {n : ℕ} (hn : n ≤ C.k)

/-- **The cells of the sites which are read lie in the zone of the bounds.** -/
theorem toTorus_subset_readZone {Z : Set (Site (SequenceAverages.N0 D.toSeqDom))} {V : Finset (Site C.size)} (h : ∀ z ∈ V, z.cast D.size_eq_N0 ∈ Z) :
    C.toTorus V ⊆ readZone (S := D.toSeqDom) hn Z := by
  refine Set.Subset.trans ?_ (gset_eq_toTorus D hn (readCubes (S := D.toSeqDom) hn Z)).ge
  exact Scales.toTorus_mono fun z hz => mem_unionSites.2 (Set.mem_of_eq_of_mem (cubeOf_stepGrid D hn z).symm (Finset.mem_coe.2 ((ef_mem_gset_iff (S := D.toSeqDom) hn).1
    ((ef_mem_readZone_iff (S := D.toSeqDom) hn).2 ⟨_, h z hz, rfl⟩))))

/-- **The same with the support `W₀` of the pair**, for the set of the bounds of the gauge field and for that of the forms. -/
theorem toTorus_subset_zones {Z : Set (Site (SequenceAverages.N0 D.toSeqDom))} {W₀ V : Finset (Site C.size)} (h : ∀ z ∈ V, z.cast D.size_eq_N0 ∈ Z ∧ z ∈ W₀) :
    C.toTorus V ⊆ RetainedSmallField.tilde D.toSeqDom (gridSide D.toSeqDom (D.toSeqDom.L ^ D.toSeqDom.mM) n) (readZone (S := D.toSeqDom) hn Z) ∩
        latSupport D.toSeqDom (Site.cast D.size_eq_N0 '' (W₀ : Set (Site C.size))) ∧
      C.toTorus V ⊆ readZone (S := D.toSeqDom) hn Z ∩ latSupport D.toSeqDom (Site.cast D.size_eq_N0 '' (W₀ : Set (Site C.size))) := by
  have h2 := toTorus_subset_readZone hn fun z hz => (h z hz).1
  have h4 : C.toTorus V ⊆ latSupport D.toSeqDom (Site.cast D.size_eq_N0 '' (W₀ : Set (Site C.size))) := fun v hv x hx => by
    have h3 : x ∈ D.toSeqDom.ef ⁻¹' C.toTorus V := show D.toSeqDom.ef x ∈ C.toTorus V from Set.mem_of_eq_of_mem hx hv
    rw [D.ef_preimage_toTorus] at h3
    obtain ⟨z, hz, rfl⟩ := h3
    exact ⟨z, (h z hz).2, rfl⟩
  exact ⟨Set.subset_inter (h2.trans Set.subset_union_left) h4, Set.subset_inter h2 h4⟩

/-- A site which is read, in the support of the pair, lies in the set of the bounds of the forms. -/
theorem ef_mem_readZone_inter {Z : Set (Site (SequenceAverages.N0 D.toSeqDom))} {W₀ : Finset (Site C.size)} {y : Site C.size} (h1 : y.cast D.size_eq_N0 ∈ Z) (h2 : y ∈ W₀) :
    D.toSeqDom.ef (y.cast D.size_eq_N0) ∈ readZone (S := D.toSeqDom) hn Z ∩ latSupport D.toSeqDom (Site.cast D.size_eq_N0 '' (W₀ : Set (Site C.size))) :=
  ⟨(ef_mem_readZone_iff (S := D.toSeqDom) hn).2 ⟨_, h1, rfl⟩, ef_mem_latSupport.2 ⟨y, h2, rfl⟩⟩

omit hn in
/-- **The plaquettes at a site** lie in a set which contains the sites within two sites of it. -/
theorem plaqIn_of_near_two {Ys : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} {z : Site C.size}
    (h : ∀ y : Site C.size, dinf y z ≤ 2 → D.toSeqDom.ef (y.cast D.size_eq_N0) ∈ Ys) (μ ν : Fin 4) :
    LatticePaths.PlaqIn (RetainedSmallField.fineSet D.toSeqDom Ys) μ ν (z.cast D.size_eq_N0) := by
  have key : ∀ y : Site (SequenceAverages.N0 D.toSeqDom), dinf y (z.cast D.size_eq_N0) ≤ 2 → y ∈ RetainedSmallField.fineSet D.toSeqDom Ys := fun y hy => by
    obtain ⟨y, rfl⟩ := Site.cast_surjective D.size_eq_N0 y
    exact h y ((dinf_cast D.size_eq_N0 y z).symm.trans_le hy)
  exact ⟨key _ ((dinf_self _).trans_le (Nat.zero_le 2)), key _ ((CoreLean.dinf_add_unit _ μ).trans one_le_two), key _ ((CoreLean.dinf_add_unit _ ν).trans one_le_two),
    key _ ((dinf_triangle _ (z.cast D.size_eq_N0 + unit _ μ) _).trans (Nat.add_le_add (CoreLean.dinf_add_unit _ ν) (CoreLean.dinf_add_unit _ μ)))⟩

end Zone

/-! ### The distance of the walks from `Ω₁` -/

/-- **The walks of a step with the Dirichlet domain `collarDomain` lie within `3Ma₀` of `Ω₁`.** -/
theorem exists_dist_le_of_mem_walkZone {S : SeqDom} {n mw RW : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM} {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR S.collarDomain} (hn : n ≤ S.k) (hMw : (24 + 2 * RW) * S.L ^ mw * S.L ≤ S.L ^ S.mM)
    {y : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))} (hy : y ∈ walkZone hD RW) : ∃ v ∈ S.Ω 1, dist (S.ef y) v ≤ 3 * S.collarSide :=
  walkZone_subset (isWalkSupport_collarDomain hn hMw (W := {x | ∃ v ∈ S.Ω 1, dist (S.ef x) v ≤ 3 * S.collarSide}) fun _ v hv h => ⟨v, hv, h⟩) hy

/-- **The sites within `3M` of the walks lie in the support of the label.** -/
theorem Label.mem_support_of_dinf_walkZone {C : CubeSystem} {ord : ℕ} (ℓ' : Label C ord) (h : 1 ≤ ord) {n mw RW : ℕ} {hmw : mw ≤ (oldSeq ℓ'.toDomainSeq.toSeqDom n).mM}
    {hC : RetainedBaseCells (oldSeq ℓ'.toDomainSeq.toSeqDom n) mw} {hM : 12 ≤ (walkSeq ℓ'.toDomainSeq.toSeqDom n mw hmw hC).L ^ (walkSeq ℓ'.toDomainSeq.toSeqDom n mw hmw hC).mM}
    {hR : 12 * (walkSeq ℓ'.toDomainSeq.toSeqDom n mw hmw hC).L ≤ (walkSeq ℓ'.toDomainSeq.toSeqDom n mw hmw hC).R}
    {hD : GridDirichlet (walkSeq ℓ'.toDomainSeq.toSeqDom n mw hmw hC) hM hR ℓ'.toDomainSeq.toSeqDom.collarDomain} (hn : n ≤ C.k)
    (hMw : (24 + 2 * RW) * C.L ^ mw * C.L ≤ C.L ^ C.eM) (hL6 : 6 ≤ C.L) {y : Site (SequenceAverages.N0 ℓ'.toDomainSeq.toSeqDom)} (hy : y ∈ walkZone hD RW) {z : Site C.size}
    (hz : dinf (z.cast ℓ'.toDomainSeq.size_eq_N0) y ≤ 3 * C.L ^ C.eM) : z ∈ ℓ'.support := by
  obtain ⟨v, hv, hyv⟩ := exists_dist_le_of_mem_walkZone (S := ℓ'.toDomainSeq.toSeqDom) hn hMw hy
  have h1 : dist (ℓ'.toDomainSeq.toSeqDom.ef (z.cast ℓ'.toDomainSeq.size_eq_N0)) (ℓ'.toDomainSeq.toSeqDom.ef y) ≤ 3 * ℓ'.toDomainSeq.toSeqDom.collarSide := by
    rw [dist_ef_eq]
    have h2 : ((dinf (z.cast ℓ'.toDomainSeq.size_eq_N0) y : ℕ) : ℝ) ≤ 3 * ((C.L ^ C.eM : ℕ) : ℝ) := by exact_mod_cast hz
    refine (mul_le_mul_of_nonneg_right h2 (SequenceAverages.a0_pos ℓ'.toDomainSeq.toSeqDom).le).trans_eq ?_
    unfold SeqDom.collarSide
    simp only [sp, a0, pow_zero, one_mul]
    exact mul_assoc _ _ _
  have h3 : 6 * ℓ'.toDomainSeq.toSeqDom.collarSide ≤ ((ℓ'.toDomainSeq.toSeqDom.L ^ ℓ'.toDomainSeq.toSeqDom.mM : ℕ) : ℝ) * sp ℓ'.toDomainSeq.toSeqDom.L ℓ'.toDomainSeq.toSeqDom.k 1 := by
    have h4 := mul_le_mul_of_nonneg_right (show (6 : ℝ) ≤ ℓ'.toDomainSeq.toSeqDom.L by exact_mod_cast hL6) ℓ'.toDomainSeq.toSeqDom.collarSide_pos.le
    rw [sp_succ]
    unfold SeqDom.collarSide at h4 ⊢
    linarith only [h4]
  have h6 := DomainSeq.Support.near_one (D := ℓ'.toDomainSeq) (W := ℓ'.support) (fun _ _ hy hxy => ℓ'.mem_support_of_dinf_le h hy hxy) (z.cast ℓ'.toDomainSeq.size_eq_N0) v hv
    (((dist_triangle _ (ℓ'.toDomainSeq.toSeqDom.ef y) _).trans (add_le_add h1 hyv)).trans ((le_of_eq (by ring)).trans h3))
  exact Finset.mem_coe.1 (Site.cast_mem_image_cast.1 h6)

/-! ### The supports of the walks -/

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {hj : n + 1 ≤ S.seqDom.k} {mw RW : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM}
  {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {hM : 12 ≤ (walkSeq S.seqDom n mw hmw hC).L ^ (walkSeq S.seqDom n mw hmw hC).mM}
  {hR : 12 * (walkSeq S.seqDom n mw hmw hC).L ≤ (walkSeq S.seqDom n mw hmw hC).R} {hD : GridDirichlet (walkSeq S.seqDom n mw hmw hC) hM hR S.seqDom.collarDomain}
  {Y : Finset (stepGrid S.seqDom (Nat.le_of_succ_le hj)).Idx} {X : Finset (C.pi (n + 1) hk).Idx} {k : ℕ}

namespace HistoryTests.BoundaryChangeStep

/-- **The supports of the walks which stay in the neighbourhood of a component** lie in `Ω_n`, and the sites within two sites of them lie in the support `X^♮` of the new boundary term, and in the support `W` of the label, if
the domain `Y` of the walk is collected into `X`. -/
theorem walkSupport_spec (hMw : (24 + 2 * RW) * C.L ^ mw * C.L ≤ C.L ^ C.eM) (hL6 : 6 ≤ C.L) (hM2 : 2 ≤ C.L ^ C.eM) {m : ℕ} (hm : m + 2 ≤ C.R (n + 1))
    (hY : CubeGrid.activityCentre (stepGrid S.seqDom (Nat.le_of_succ_le hj)) (stepGrid S.seqDom hj) Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx))
    (hg : C.eM + n ≤ C.mT + C.k) {Xc : S.Comp} {Xw : Set (Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC)))} (hcomp : Xw ⊆ S.compRegion m Xc) (hzone : Xw ⊆ walkZone hD RW)
    (hX : ∀ y ∈ Xw, (stepGrid S.seqDom (Nat.le_of_succ_le hj)).cubeOf y ∈ Y) :
    (ℓ.step σ S.hLR).toDomainSeq.walkSupport hg Xw ⊆ (ℓ.step σ S.hLR).toDomainSeq.Ω n ∧
      ∀ z ∈ (ℓ.step σ S.hLR).toDomainSeq.walkSupport hg Xw, ∀ y : Site C.size, dinf y z ≤ 2 →
        y ∈ (ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X ∧ y ∈ (ℓ.step σ S.hLR).support := by
  have h1 := S.walkSupport_subset hm hcomp hg
  refine ⟨h1, fun z hz (y : Site C.size) hy => ?_⟩
  obtain ⟨c, hc, hcz⟩ := Cubes.mem_enlarge.1 (mem_unionSites.1 hz)
  obtain ⟨-, x, hx, rfl⟩ := (@Finset.mem_filter _ _ (_) _ _).1 hc
  have h2 : dinf y x ≤ 3 * C.L ^ (C.eM + n) := by
    have h3 : dinf z x ≤ 2 * C.L ^ (C.eM + n) := by
      rw [dinf_comm]
      exact CubeGrid.dinf_le_of_near hcz
    have h4 : 2 ≤ C.L ^ (C.eM + n) := (two_le_side (S := S.seqDom) hM2 n).trans_eq (pow_add _ _ _).symm
    have h5 := dinf_triangle y z x
    omega
  refine ⟨(ℓ.step σ S.hLR).mem_boundarySupport.2 (Or.inl ?_), ?_⟩
  · have h3 := cast_mem_unionSites_of_dinf (S := S) (hj := hj) hY (x := y.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) (hX _ hx) (by
      rw [dinf_cast]
      exact h2)
    rwa [Site.cast_cast_symm] at h3
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · refine (ℓ.step σ S.hLR).mem_support_of_dinf_walkZone (Nat.succ_pos n) hk.le hMw hL6 (hzone hx) (z := y) ?_
    rw [dinf_cast]
    refine h2.trans_eq ?_
    rw [h0]
    rfl
  · exact (ℓ.step σ S.hLR).mem_support_of_dinf_le (Nat.succ_pos n) ((ℓ.step σ S.hLR).toDomainSeq.Ω_anti h0 (h1 hz)) (hy.trans (hM2.trans (Nat.le_mul_of_pos_right _ C.L_pos)))

/-- **The sites within two sites of the zone of the walks in `Y`** lie in the support `X^♮` of the term and in the support of the label. -/
theorem mem_supports_of_mem_walkZone (hMw : (24 + 2 * RW) * C.L ^ mw * C.L ≤ C.L ^ C.eM) (hL6 : 6 ≤ C.L) (hM2 : 2 ≤ C.L ^ C.eM)
    (hY : CubeGrid.activityCentre (stepGrid S.seqDom (Nat.le_of_succ_le hj)) (stepGrid S.seqDom hj) Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx))
    {x z : Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))} (hx : (stepGrid S.seqDom (Nat.le_of_succ_le hj)).cubeOf x ∈ Y) (hzone : x ∈ walkZone hD RW)
    (hz : dinf z x ≤ 2) : z.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X ∧
      z.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (ℓ.step σ S.hLR).support := by
  refine ⟨(ℓ.step σ S.hLR).mem_boundarySupport.2 (Or.inl (cast_mem_unionSites_of_dinf hY hx (hz.trans ?_))),
    (ℓ.step σ S.hLR).mem_support_of_dinf_walkZone (Nat.succ_pos n) hk.le hMw hL6 hzone ?_⟩
  · exact (two_le_side (S := S.seqDom) hM2 n).trans ((Nat.le_mul_of_pos_left _ (by norm_num)).trans_eq (congrArg (3 * ·) (pow_add _ _ _).symm))
  · exact (congrArg (fun q => dinf q x) (Site.cast_cast_symm (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 z)).trans_le (by omega)

/-- **The bonds of `Y` in the zone of the walks are interior bonds** of a set which contains the sites of `X^♮ ∩ W`. -/
theorem isInteriorBond_of_mem_walkZone (hMw : (24 + 2 * RW) * C.L ^ mw * C.L ≤ C.L ^ C.eM) (hL6 : 6 ≤ C.L) (hM2 : 2 ≤ C.L ^ C.eM)
    (hY : CubeGrid.activityCentre (stepGrid S.seqDom (Nat.le_of_succ_le hj)) (stepGrid S.seqDom hj) Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx))
    {Z : Set (Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC)))} (hZ : ∀ z ∈ (ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X, z ∈ (ℓ.step σ S.hLR).support →
      z.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 ∈ Z)
    {x : Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))} (hx : (stepGrid S.seqDom (Nat.le_of_succ_le hj)).cubeOf x ∈ Y) (hzone : x ∈ walkZone hD RW) (μ : Fin 4) :
    IsInteriorBond (walkSeq S.seqDom n mw hmw hC) Z μ x :=
  isInteriorBond_of_near_two (S := walkSeq S.seqDom n mw hmw hC) (fun z hz => by
    obtain ⟨h1, h2⟩ := mem_supports_of_mem_walkZone (k := k) hMw hL6 hM2 hY hx hzone hz
    exact Set.mem_of_eq_of_mem (Site.cast_cast_symm _ _).symm (hZ _ h1 h2)) μ

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean

end
