module

public import CoreLean.WilsonLoop.Core.StepBoundaryVanishing
public import CoreLean.WilsonLoop.Core.WalkReadable
public import CoreLean.WilsonLoop.Core.ComponentSites
public import CoreLean.WilsonLoop.Core.BoundarySupport
public import CoreLean.WilsonLoop.Core.StepGeometrySupport

@[expose] public section

/-!
# The terms of a step read the pair on the support of the new boundary term

Core, `def:other-terms`(ii) with the remark after it, and the proof of `thm:step-density`. The support `X^♮` of the new boundary term with the domain `X` contains `X` and the
`k` layers of cubes about those cubes of `X` which lie within `k` layers of the region `Z_{n+1}` of large fields. The mean of the inner field at a bond `b` of `X` reads the pair
on the set `X_r(b)`, and only if an outer bond starts there; such a bond has an end in `Z_{n+1}`, so that `b` is within the range of `Z_{n+1}` and `X_r(b)` lies in `X^♮`.

* `HistoryTests.BoundaryChangeStep.mem_boundarySupport_of_mem_nearX`: the sites which the terms of the inner integral read lie in `X^♮`.
* `HistoryTests.BoundaryChangeStep.cast_mem_unionSites_of_dinf`: the sites within three cubes of a domain `Y` of `π_n` which is collected into `X` lie in `X`;
  `mem_unionSites_of_mem_walkSupport`: so do the supports of the walks with the sets in `Y`.
* `HistoryTests.BoundaryChangeStep.fineRec_mem_reachBondsIn`: the bonds of `𝖲` which start near `X` lie in the piece of `X^♮` at which the term reads the boundary field;
  `exists_dinf_le_of_mem_nearX`: the sites which the inner integral reads are near `X`.
* `Label.isWalkSupport_support`: the walks of the step lie in the support `W` of the label, on which the pair is given (`walkZone_subset`).
-/

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {Λ : Finset (C.r (n + 1) hk).Idx}
  {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ S.seqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))} [Fact (S.seqDom.IsWide ΩD)] {A : ActStep S.P.hG rM F hj hmw hC ΩD γ CD}

namespace HistoryTests.BoundaryChangeStep

/-- **The sites which the terms of the inner integral of `X` read, and their neighbours, lie in the support `X^♮`** of the new boundary term, for a range of `k` cubes which exceeds the range
`r + R_K` of the mean, in units of `a_n`, by one spacing. -/
theorem mem_boundarySupport_of_mem_nearX (hΛ : Λ ⊆ Cubes.shrink 1 (σ.region : Finset _)) (hnew : σ.newΛ = Λ) {rr : ℝ} {t k : ℕ}
    (hr : rr + diamC (walkSeq S.seqDom n mw hmw hC) F.RW ≤ t) (ht : t + 1 ≤ k * (C.M * C.L)) {X : Finset (C.pi (n + 1) hk).Idx}
    {x : Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))} (hx : x ∈ A.nearX (S.innerSet Λ) rr X)
    {z : Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))} (hzx : dinf z x ≤ 1) :
    z.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X := by
  rcases hx with hx | ⟨b, ⟨hbX, c₂, hc₂, c', hc', hd⟩, c, hc, hx⟩
  · exact ((ℓ.step σ S.hLR).mem_boundarySupport).2 (Or.inl (cast_mem_unionSites_of_mem_gset hj
      (ef_mem_gset_of_mem_Xminus (S := S.seqDom) hj ((Nat.succ_pos n).trans_le hj) hx hzx)))
  · obtain rfl : c = c₂ := Subtype.ext (hc.symm.trans hc₂)
    -- the first end of the bond lies in `X`
    have h1 : (walkSeq S.seqDom n mw hmw hC).ef (cm c) ∈ gset S.seqDom (n + 1) X := by
      have h2 : (walkSeq S.seqDom n mw hmw hC).ef (cm c) = levelPoint S.seqDom n b.2 :=
        (BlockFormDirichlet.LayerBump.ef_initialFine (walkSeq S.seqDom n mw hmw hC) c).trans (congrArg (fun p => p.2.1) hc).symm
      rw [h2]
      exact hbX.2.1
    have hp := cast_mem_unionSites_of_mem_gset hj h1
    -- the outer bond has an end in `Z_{n+1}`
    obtain ⟨-, h4, h5⟩ := S.outerEnd_spec hΛ hc'
    have hz : S.outerEnd Λ c' ∈ (ℓ.step σ S.hLR).Z (n + 1) := by
      show _ ∈ ((ℓ.step σ S.hLR).Λ (n + 1))ᶜ
      rw [ℓ.step_Λ_succ, hnew]
      exact Finset.mem_compl.2 h4
    have near : ∀ {y : Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))}, y ∈ nearSet rr F.RW (cm c) →
        dinf ((cm c).cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm) (y.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ≤ t * C.L ^ n := fun hy =>
      not_lt.1 fun h3 => (S.lt_dF_of_lt_dinf h3).not_ge (hy.trans hr)
    have hside : (t + 1) * C.L ^ n ≤ k * (C.pi (n + 1) hk).side := by
      rw [C.pi_side, pow_succ', ← mul_assoc C.M, ← mul_assoc k]
      exact Nat.mul_le_mul_right _ ht
    have hside' : t * C.L ^ n + 1 ≤ k * (C.pi (n + 1) hk).side :=
      (Nat.add_le_add_left (Nat.one_le_pow n C.L C.L_pos) _).trans ((Nat.succ_mul _ _).symm.le.trans hside)
    have h6 := (dinf_triangle _ _ _).trans (Nat.add_le_add (near hd) h5)
    refine ((ℓ.step σ S.hLR).mem_boundarySupport).2 (Or.inr (Or.inl (mem_unionSites.2 (Cubes.mem_enlargeIter.2 ⟨_, Finset.mem_inter.2 ⟨mem_unionSites.1 hp,
      Cubes.mem_enlargeIter.2 ⟨_, Label.cubeOf_mem_largeCubes hz, CubeGrid.near_of_dinf_le_mul_side ?_⟩⟩, CubeGrid.near_of_dinf_le_mul_side ?_⟩))))
    · rw [dinf_comm]
      exact (h6.trans_eq (Nat.succ_mul _ _).symm).trans hside
    · refine ((dinf_triangle _ (x.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm) _).trans (Nat.add_le_add (near hx) ?_)).trans hside'
      exact (dinf_cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm x z).trans_le ((Blocks.dinf_comm _ _).trans_le hzx)

/-- **The sites within three cubes of `π_n` of a domain `Y` which is collected into `X`** lie in `X`: `Y^{∼3} ⊂ X`. -/
theorem cast_mem_unionSites_of_dinf {Y : Finset (stepGrid S.seqDom (Nat.le_of_succ_le hj)).Idx} {X : Finset (C.pi (n + 1) hk).Idx}
    (hY : CubeGrid.activityCentre (stepGrid S.seqDom (Nat.le_of_succ_le hj)) (stepGrid S.seqDom hj) Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx))
    {x y : Site (SequenceAverages.N0 S.seqDom)} (hy : (stepGrid S.seqDom (Nat.le_of_succ_le hj)).cubeOf y ∈ Y)
    (h : dinf x y ≤ 3 * (stepGrid S.seqDom (Nat.le_of_succ_le hj)).side) : x.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (C.pi (n + 1) hk).unionSites X := by
  have h1 : (stepGrid S.seqDom (Nat.le_of_succ_le hj)).side ∣ (stepGrid S.seqDom hj).side := pow_dvd_pow _ (Nat.add_le_add_left n.le_succ _)
  exact cast_mem_unionSites_of_mem_gset hj ((ef_mem_gset_iff hj).2 (hY (CubeGrid.mem_activityCentre.2 ⟨_, Cubes.mem_enlargeIter.2 ⟨_, hy,
    CubeGrid.near_of_dinf_le (by rwa [dinf_comm])⟩, CubeGrid.parent_cubeOf h1 x⟩)))

/-- **The supports of the walks with the sets in `Y`** lie in `X`, if `Y` is collected into `X`. -/
theorem mem_unionSites_of_mem_walkSupport {Y : Finset (stepGrid S.seqDom (Nat.le_of_succ_le hj)).Idx} {X : Finset (C.pi (n + 1) hk).Idx}
    (hY : CubeGrid.activityCentre (stepGrid S.seqDom (Nat.le_of_succ_le hj)) (stepGrid S.seqDom hj) Y ⊆ (X : Finset (stepGrid S.seqDom hj).Idx))
    (hg : C.eM + n ≤ C.mT + C.k) {Xw : Set (Site (SequenceAverages.N0 S.seqDom))} (hX : ∀ y ∈ Xw, (stepGrid S.seqDom (Nat.le_of_succ_le hj)).cubeOf y ∈ Y) {z : Site C.size}
    (hz : z ∈ (ℓ.step σ S.hLR).toDomainSeq.walkSupport hg Xw) : z ∈ (C.pi (n + 1) hk).unionSites X := by
  classical
  obtain ⟨c, hc, hcz⟩ := Cubes.mem_enlarge.1 (mem_unionSites.1 hz)
  obtain ⟨-, y, hy, rfl⟩ := Finset.mem_filter.1 hc
  have h1 : dinf z y ≤ 2 * C.L ^ (C.eM + n) := by
    rw [dinf_comm]
    exact CubeGrid.dinf_le_of_near hcz
  have h2 := cast_mem_unionSites_of_dinf (S := S) (hj := hj) hY (x := z.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) (hX _ hy) (by
    rw [dinf_cast]
    exact h1.trans (Nat.mul_le_mul_right _ (by norm_num)))
  rwa [Site.cast_cast_symm] at h2

/-- The sites which the terms of the inner integral of `X` read lie within the range of the mean of `X`. -/
theorem exists_dinf_le_of_mem_nearX {rr : ℝ} {t : ℕ} (hr : rr + diamC (walkSeq S.seqDom n mw hmw hC) F.RW ≤ t) {X : Finset (C.pi (n + 1) hk).Idx}
    {x : Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))} (hx : x ∈ A.nearX (S.innerSet Λ) rr X) :
    ∃ p ∈ (C.pi (n + 1) hk).unionSites X, dinf p (x.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ≤ t * C.L ^ n := by
  rcases hx with hx | ⟨b, ⟨hbX, -⟩, c, hc, hx⟩
  · exact ⟨_, cast_mem_unionSites_of_mem_gset hj hx.1, by rw [dinf_self]; exact Nat.zero_le _⟩
  · have h1 : (walkSeq S.seqDom n mw hmw hC).ef (cm c) ∈ gset S.seqDom (n + 1) X := by
      have h2 : (walkSeq S.seqDom n mw hmw hC).ef (cm c) = levelPoint S.seqDom n b.2 :=
        (BlockFormDirichlet.LayerBump.ef_initialFine (walkSeq S.seqDom n mw hmw hC) c).trans (congrArg (fun p => p.2.1) hc).symm
      rw [h2]
      exact hbX.2.1
    exact ⟨_, cast_mem_unionSites_of_mem_gset hj h1, not_lt.1 fun h3 => (S.lt_dF_of_lt_dinf h3).not_ge (hx.trans hr)⟩

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The bonds of `𝖲` near `X` are bonds at which the new boundary term reads the boundary field**: a bond of `𝖲` has an end in `Z_{n+1}`, so that it lies in the piece
`(X ∩ Z_{n+1}^{[k]})^{[k]}` of the support, if it starts within `t` spacings `a_n` of `X` and the range `k` is larger by one spacing. -/
theorem fineRec_mem_reachBondsIn (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) (hnew : σ.newΛ = Λ) {t k : ℕ} (ht : t + 1 ≤ k * (C.M * C.L)) {X : Finset (C.pi (n + 1) hk).Idx}
    {Sb : ℕ → Set (Fin 4 × Site C.size)} (hSb : Sb (n + 1) = (ℓ.step σ S.hLR).boundaryBonds (n + 1)) {b : Bd S.seqDom n} (hb : b ∈ S.castBonds S.boundaryBonds)
    {p : Site C.size} (hp : p ∈ (C.pi (n + 1) hk).unionSites X)
    (hd : dinf p ((fineRec hmw hC b).2.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ≤ t * C.L ^ n) :
    (b.1, (fineRec hmw hC b).2.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ∈
      ((ℓ.step σ S.hLR).boundaryGeometry (n + 1) hk).reachBondsIn Sb 0 k X (n + 1) := by
  set D := (ℓ.step σ S.hLR).toDomainSeq with hD
  obtain ⟨μ, y'⟩ := b
  obtain ⟨y, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hk.le) y'
  have hb1 : (μ, y) ∈ S.boundaryBonds := by
    have h : (μ, (y.cast (D.cellNum_eq_nn hk.le)).cast (D.cellNum_eq_nn hk.le).symm) ∈ S.boundaryBonds := hb
    rwa [Site.cast_symm_cast] at h
  have hx : (fineRec hmw hC (μ, y.cast (D.cellNum_eq_nn hk.le))).2.cast D.size_eq_N0.symm = (C.cells n hk.le).centre y :=
    (congrArg (fun q => Site.cast D.size_eq_N0.symm q) (D.ups_cast hk.le y)).trans (Site.cast_symm_cast _ _)
  rw [hx] at hd ⊢
  -- one end lies in `Z_{n+1}`
  have h1 := (Scales.mem_unitStarBondsOut.1 (Label.unitBond_mem_unitStarBondsOut_of_mem_stepBoundaryBonds σ S.hLR hΛ hb1)).2
  rw [Scales.mem_bondsWithin] at h1
  have h2 : dinf ((C.cells n hk.le).centre y) ((C.cells n hk.le).centre (y + unit _ μ)) ≤ C.L ^ n := dinf_centre_add_unit_le (g := C.cells n hk.le) y μ
  have h3 : dinf p ((C.cells n hk.le).centre (y + unit _ μ)) ≤ (t + 1) * C.L ^ n :=
    ((dinf_triangle _ _ _).trans (Nat.add_le_add hd h2)).trans_eq (Nat.succ_mul _ _).symm
  have h4 : dinf p ((C.cells n hk.le).centre y) ≤ (t + 1) * C.L ^ n := hd.trans (Nat.mul_le_mul_right _ (Nat.le_succ t))
  have hside : (t + 1) * C.L ^ n ≤ k * (C.pi (n + 1) hk).side := by
    rw [C.pi_side, pow_succ', ← mul_assoc C.M, ← mul_assoc k]
    exact Nat.mul_le_mul_right _ ht
  obtain ⟨z, hz, hpz⟩ : ∃ z ∈ (ℓ.step σ S.hLR).Z (n + 1), dinf p z ≤ (t + 1) * C.L ^ n := by
    have hZ : ∀ {z : Site C.size}, z ∉ (C.r (n + 1) hk).unionSites Λ → z ∈ (ℓ.step σ S.hLR).Z (n + 1) := fun {z} h => by
      show _ ∈ ((ℓ.step σ S.hLR).Λ (n + 1))ᶜ
      rw [ℓ.step_Λ_succ, hnew]
      exact Finset.mem_compl.2 h
    by_cases h : (C.cells n hk.le).centre y ∈ (C.r (n + 1) hk).unionSites Λ
    · exact ⟨_, hZ fun h' => h1 ⟨h, h'⟩, h3⟩
    · exact ⟨_, hZ h, h4⟩
  have hin : ∀ {u : Site C.size}, dinf p u ≤ (t + 1) * C.L ^ n → u ∈ (C.pi (n + 1) hk).unionSites ((ℓ.step σ S.hLR).largeLayers (n + 1) hk k (Cubes.enlargeIter 0 X)) :=
    fun {u} hu => mem_unionSites.2 (Cubes.mem_enlargeIter.2 ⟨_, Finset.mem_inter.2 ⟨mem_unionSites.1 hp, Cubes.mem_enlargeIter.2 ⟨_, Label.cubeOf_mem_largeCubes hz,
      CubeGrid.near_of_dinf_le_mul_side (by rw [dinf_comm]; exact hpz.trans hside)⟩⟩, CubeGrid.near_of_dinf_le_mul_side (hu.trans hside)⟩)
  refine BoundaryGeometry.mem_reachBondsIn _ |>.2 ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ?_, hin h4, ?_⟩
  · rw [hSb]
    exact hb1
  · have h5 := centre_add_unit_eq (C.cells n hk.le) y μ
    exact Set.mem_of_eq_of_mem h5.symm (hin h3)

end HistoryTests.BoundaryChangeStep

/-! ### The support of the label -/

namespace Label

variable {ord : ℕ} (ℓ' : Label C ord)

/-- The support of a label contains the sites within the side `Ma₁` of a cube of `π₁` of `Ω₁`. -/
theorem mem_support_of_dinf_le (h : 1 ≤ ord) {x y : Site C.size} (hy : y ∈ ℓ'.Ω 1) (hxy : dinf x y ≤ C.L ^ C.eM * C.L) : x ∈ ℓ'.support := by
  have hc : (C.pi 1 (h.trans ℓ'.ord_le)).cubeOf y ∈ (C.pi 1 (h.trans ℓ'.ord_le)).inner (ℓ'.Ω 1) := by
    rw [← (ℓ'.isUnion_Ω 1 h).unionSites_inner, CubeGrid.mem_unionSites] at hy
    exact hy
  rw [ℓ'.support_of_one_le h, CubeGrid.mem_unionSites, Cubes.mem_enlarge]
  refine ⟨_, hc, CubeGrid.near_of_dinf_le (g := C.pi 1 (h.trans ℓ'.ord_le)) ?_⟩
  rw [dinf_comm, one_mul]
  exact hxy

/-- **The support of a label is a support of the walks of a step** on the Dirichlet domain `collarDomain`, when `(24 + 2R_W)L·M_w ≤ M`. -/
theorem isWalkSupport_support (h : 1 ≤ ord) {n mw RW : ℕ} (hn : n ≤ C.k) (hM : (24 + 2 * RW) * C.L ^ mw * C.L ≤ C.L ^ C.eM) :
    IsWalkSupport ℓ'.toDomainSeq.toSeqDom n mw RW ℓ'.toDomainSeq.toSeqDom.collarDomain
      (Site.cast ℓ'.toDomainSeq.size_eq_N0 '' (ℓ'.support : Set (Site C.size))) :=
  (DomainSeq.Support.collarDomain_conditions hn hM fun _ _ hy hxy => ℓ'.mem_support_of_dinf_le h hy hxy).2

end Label

end WilsonLoop

end CoreLean

end
