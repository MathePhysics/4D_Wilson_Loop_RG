module

public import CoreLean.WilsonLoop.Core.StepPolymerSum
public import CoreLean.WilsonLoop.Core.OuterVanishing

@[expose] public section

/-!
# The outer terms of a step vanish away from the large fields

Core, the proof of `thm:step-density`, "The boundary terms vanish away from `Z_{n+1}`": let the cubes of a set `X` of cubes of `π_{n+1}` lie in `Λ^{∼-1}`. Then no
bond of `𝖡^out` and no bond of `𝖲` starts in `X`, so that the terms `ℜ(X)`, `𝔚(X)`, `𝖩(X)`, and `v'(X)` vanish.

* `HistoryTests.BoundaryChangeStep.dataOf_eq_zero_of_dinf`, `dataOf_eq_zero`: the outer field vanishes at the bonds which start near `Λ^{∼-1}` or in it.
* `HistoryTests.BoundaryChangeStep.jacobianPolymer_eq_zero`: `𝖩(X) = 0`.
* `HistoryTests.BoundaryChangeStep.remainderTerm_outer_eq_zero`: a collected term vanishes if its potentials do at the domains without an outer bond.
* `HistoryTests.BoundaryChangeStep.not_disjoint_gset`: the domains collected into `X` meet `Λ`.
* `HistoryTests.BoundaryChangeStep.stepPolymer_eq_of_subset`: `P(X) = 𝖤^ã(X) + 𝖤^d(X) + 𝖹(X)`.
-/

open Finset MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep

/-- **A site near the shrunk region lies in the region.** -/
theorem CubeGrid.mem_unionSites_of_mem_shrink {m : ℕ} [NeZero m] {g : CubeGrid m} {Λ : Finset g.Idx} {x y : Site m} (hx : x ∈ g.unionSites (Cubes.shrink 1 Λ))
    (h : dinf x y ≤ g.side) : y ∈ g.unionSites Λ :=
  mem_unionSites.2 (Cubes.mem_shrink.1 (mem_unionSites.1 hx) _ (near_of_dinf_le_mul_side (h.trans_eq (one_mul _).symm)))

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {Λ : Finset (C.r (n + 1) hk).Idx}
  {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ S.seqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))} [Fact (S.seqDom.IsWide ΩD)] (A : ActStep S.P.hG rM F hj hmw hC ΩD γ CD)

namespace HistoryTests.BoundaryChangeStep

omit [NeZero N] [CompactSpace G.carrier] in
/-- The spacing `a_n` is at most the side of a cube of `𝗋_{n+1}`. -/
theorem pow_le_r_side : C.L ^ n ≤ (C.r (n + 1) hk).side := by
  rw [C.r_side]
  exact (Nat.pow_le_pow_right C.L_pos (Nat.le_succ n)).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)))

/-- **Where the outer field does not vanish** the chosen end of the bond lies in `Ω_{n+1} \ Λ`, within `a_n` of the first end. -/
theorem outerEnd_of_dataOf_ne_zero (hΛ : Λ ⊆ Cubes.shrink 1 (σ.region : Finset _)) (Aout : σ.outerBonds Λ → LieSpace S.P.hG)
    {c : LBond (walkSeq S.seqDom n mw hmw hC)} (h : A.dataOf S.size_eq (σ.outerBonds Λ) Aout c ≠ 0) :
    S.outerEnd Λ c ∈ (C.r (n + 1) hk).unionSites (σ.region : Finset _) ∧ S.outerEnd Λ c ∉ (C.r (n + 1) hk).unionSites Λ ∧
      dinf ((cm c).cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm) (S.outerEnd Λ c) ≤ C.L ^ n := by
  have h1 : c ∈ ulpS S.seqDom mw hmw hC (bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ)) := by
    by_contra h2
    refine h ?_
    have h3 := congrFun ((mem_realOn _).1 (A.dataOf_mem S.size_eq Aout)).1 c
    rw [restr_apply, ite_eq_right h2] at h3
    exact h3.symm
  have h2 : bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) ⊆ bStarO S.seqDom n \ S.innerSet Λ := by
    rw [← S.bondsOf_unitBonds]
    exact fun b hb => ⟨σ.outerBonds_subset_stepUnitBonds Λ hb, fun hb' => Finset.disjoint_left.1
      (C.disjoint_unitStarBondsIn_unitStarBondsOut n hk ((C.r (n + 1) hk).unionSites σ.region) ((C.r (n + 1) hk).unionSites Λ)) hb' hb⟩
  exact S.outerEnd_spec hΛ (c := c) (by obtain ⟨b, hb, he⟩ := h1; exact ⟨b, h2 hb, he⟩)

/-- **The outer field vanishes at the bonds which start near `Λ^{∼-1}`**, within a distance which is by `a_n` smaller than the side of the cubes of `𝗋_{n+1}`. -/
theorem dataOf_eq_zero_of_dinf (hΛ : Λ ⊆ Cubes.shrink 1 (σ.region : Finset _)) (Aout : σ.outerBonds Λ → LieSpace S.P.hG)
    {c : LBond (walkSeq S.seqDom n mw hmw hC)} {x : Site C.size} (hx : x ∈ (C.r (n + 1) hk).unionSites (Cubes.shrink 1 Λ)) {t : ℕ}
    (hc : dinf x ((cm c).cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ≤ t * C.L ^ n) (ht : (t + 1) * C.L ^ n ≤ (C.r (n + 1) hk).side) :
    A.dataOf S.size_eq (σ.outerBonds Λ) Aout c = 0 := by
  by_contra h
  obtain ⟨-, h4, h5⟩ := outerEnd_of_dataOf_ne_zero A hΛ Aout h
  refine h4 (CubeGrid.mem_unionSites_of_mem_shrink hx (((dinf_triangle _ _ _).trans (Nat.add_le_add hc h5)).trans ?_))
  rwa [add_mul, one_mul] at ht

/-- **The outer field vanishes at the bonds which start in `Λ^{∼-1}`.** -/
theorem dataOf_eq_zero (hΛ : Λ ⊆ Cubes.shrink 1 (σ.region : Finset _)) (Aout : σ.outerBonds Λ → LieSpace S.P.hG)
    {c : LBond (walkSeq S.seqDom n mw hmw hC)}
    (hc : (cm c).cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (C.r (n + 1) hk).unionSites (Cubes.shrink 1 Λ)) :
    A.dataOf S.size_eq (σ.outerBonds Λ) Aout c = 0 :=
  dataOf_eq_zero_of_dinf A hΛ Aout hc (t := 0) (by rw [dinf_self]; exact Nat.zero_le _) (by rw [zero_add, one_mul]; exact pow_le_r_side)

omit [NeZero N] [CompactSpace G.carrier] in
/-- Both ends of a bond lie within the spacing `a_n` of the end by which it is attached to a cube. -/
theorem dinf_bondSite_le (b : Fin 4 × Site (C.cellNum n)) :
    dinf (bondSite (hk := hk) (σ := σ) b) ((C.cells n hk.le).centre b.2) ≤ C.L ^ n ∧
      dinf (bondSite (hk := hk) (σ := σ) b) ((C.cells n hk.le).centre (b.2 + unit _ b.1)) ≤ C.L ^ n := by
  have h1 : dinf ((C.cells n hk.le).centre b.2) ((C.cells n hk.le).centre (b.2 + unit _ b.1)) ≤ C.L ^ n :=
    ((C.cells n hk.le).dinf_centre_add_unit_le _ _).trans (C.cells_side n hk.le).le
  unfold bondSite
  split_ifs
  · exact ⟨by rw [dinf_self]; exact Nat.zero_le _, h1⟩
  · exact ⟨(dinf_comm _ _).trans_le h1, by rw [dinf_self]; exact Nat.zero_le _⟩

/-- **`𝖩(X) = 0`** away from the large fields: no bond of `𝖲` has an end in `X`. -/
theorem jacobianPolymer_eq_zero (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) (Aout : σ.outerBonds Λ → LieSpace S.P.hG) {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : (C.pi (n + 1) hk).unionSites X ⊆ (C.r (n + 1) hk).unionSites (Cubes.shrink 1 Λ)) : S.jacobianPolymer Λ Aout X = 0 := by
  refine (C.pi (n + 1) hk).cubePolymer_eq_zero fun u hu => boundaryJacobianTerm_of_notMem fun hb => ?_
  have h1 := hX (mem_unionSites.2 hu)
  have h2 := dinf_bondSite_le (hk := hk) (σ := σ) (C.bondOfUnitBond n hk S.unitBonds u)
  exact Label.notMem_bondsWithin_of_mem_stepBoundaryBonds σ S.hLR hΛ hb (Scales.mem_bondsWithin.2
    ⟨CubeGrid.mem_unionSites_of_mem_shrink h1 (h2.1.trans pow_le_r_side), CubeGrid.mem_unionSites_of_mem_shrink h1 (h2.2.trans pow_le_r_side)⟩)

/-- **`𝖩(X) = 0`** for a set `X` which does not meet `Ω_{n+1}`: every bond of `𝖲` has an end in `Ω_{n+1}`. -/
theorem jacobianPolymer_eq_zero_of_disjoint (Aout : σ.outerBonds Λ → LieSpace S.P.hG) {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : Disjoint ((C.pi (n + 1) hk).unionSites X) ((C.r (n + 1) hk).unionSites (σ.region : Finset _))) : S.jacobianPolymer Λ Aout X = 0 := by
  refine (C.pi (n + 1) hk).cubePolymer_eq_zero fun u hu => boundaryJacobianTerm_of_notMem fun hb => Finset.disjoint_left.1 hX (mem_unionSites.2 hu) ?_
  have h1 := (ℓ.step σ S.hLR).stepBoundaryBonds_subset_stepStarBonds hk hb
  rw [ℓ.step_Ω_succ σ S.hLR] at h1
  have h2 := Scales.mem_bondsMeeting.1 (Scales.mem_starBondsOf.1 h1).1
  unfold bondSite
  split_ifs with h
  · exact h
  · exact h2.resolve_left h

/-- The sites of a domain collected into `X` lie in `X`. -/
theorem mem_unionSites_of_mem_cubeSet {X : Finset (C.pi (n + 1) hk).Idx} {Y : Finset A.cubes.Idx}
    (hY : activityCentre A.cubes (stepGrid S.seqDom hj) Y = X) {x : Site (SequenceAverages.N0 S.seqDom)} (hx : x ∈ cubeSet A.cubes Y) :
    x.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (C.pi (n + 1) hk).unionSites X := by
  obtain ⟨z, rfl⟩ := Site.cast_surjective (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 x
  have h1 : A.cubes.side ∣ (stepGrid S.seqDom hj).side := pow_dvd_pow _ (Nat.add_le_add_left n.le_succ _)
  have h3 : (stepGrid S.seqDom hj).cubeOf (z.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ activityCentre A.cubes (stepGrid S.seqDom hj) Y :=
    cover_mono (Cubes.subset_enlargeIter 3 Y) (mem_cover.2 ⟨_, hx, parent_cubeOf h1 _⟩)
  have h2 : (stepGrid S.seqDom hj).cubeOf (z.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ (X : Finset (stepGrid S.seqDom hj).Idx) := hY ▸ h3
  rw [Site.cast_cast_symm]
  exact mem_unionSites.2 ((iff_of_eq (congrArg (· ∈ X) (cubeOf_stepGrid (ℓ.step σ S.hLR).toDomainSeq hk z))).1 h2)

/-- **A collected term vanishes away from the large fields** if its potentials vanish at the domains at whose bonds the outer fields vanish. -/
theorem remainderTerm_outer_eq_zero (hΛ : Λ ⊆ Cubes.shrink 1 (σ.region : Finset _)) {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : (C.pi (n + 1) hk).unionSites X ⊆ (C.r (n + 1) hk).unionSites (Cubes.shrink 1 Λ)) {v : Finset A.cubes.Idx → ℂ}
    (hv : ∀ Y, IsConn Y → activityCentre A.cubes (stepGrid S.seqDom hj) Y = X →
      (∀ (Aout : σ.outerBonds Λ → LieSpace S.P.hG) (c : LBond (walkSeq S.seqDom n mw hmw hC)), cm c ∈ cubeSet A.cubes Y → A.dataOf S.size_eq (σ.outerBonds Λ) Aout c = 0) → v Y = 0) :
    A.remainderTerm (stepGrid S.seqDom hj) v X = 0 :=
  A.remainderTerm_eq_zero _ fun Y hY hYX => hv Y hY hYX fun Aout c hc => dataOf_eq_zero A hΛ Aout (hX (mem_unionSites_of_mem_cubeSet A hYX hc))

/-- **The domains collected into `X` meet `Λ`.** -/
theorem not_disjoint_gset {Λ' : Finset (scaleGrid S.seqDom (n + 1)).Idx}
    (hset : ∀ z : Site C.size, C.toScales.emb z ∈ gset S.seqDom (n + 1) Λ' ↔ z ∈ (C.r (n + 1) hk).unionSites Λ) {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : (C.pi (n + 1) hk).unionSites X ⊆ (C.r (n + 1) hk).unionSites (Cubes.shrink 1 Λ)) {Y : Finset A.cubes.Idx} (hY : IsConn Y)
    (hYX : activityCentre A.cubes (stepGrid S.seqDom hj) Y = X) : ¬ Disjoint (gset S.seqDom n Y) (gset S.seqDom (n + 1) Λ') := by
  obtain ⟨q, hq⟩ := hY.nonempty
  have h1 : A.cubes.centre q ∈ cubeSet A.cubes Y := by
    change A.cubes.cubeOf (A.cubes.centre q) ∈ Y
    rwa [cubeOf_centre]
  have h2 := hX (mem_unionSites_of_mem_cubeSet A hYX h1)
  refine Set.not_disjoint_iff.2 ⟨S.seqDom.ef (A.cubes.centre q), (ef_mem_gset_iff (Nat.le_of_succ_le hj)).2 h1, ?_⟩
  rw [show S.seqDom.ef (A.cubes.centre q) = C.toScales.emb ((A.cubes.centre q).cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm) from
    (ℓ.step σ S.hLR).toDomainSeq.ef_eq_emb _]
  exact (hset _).2 (CubeGrid.mem_unionSites_of_mem_shrink h2 (by rw [dinf_self]; exact Nat.zero_le _))

/-- **The polymers away from the large fields** (Core, the proof of `thm:step-density`): for `X` in `Λ^{∼-1}` only the terms `𝖤^ã(X)`, `𝖤^d(X)`, and `𝖹(X)` of
`P(X)` remain, if the potentials of the outer field vanish at the domains at whose bonds the outer fields vanish. -/
theorem stepPolymer_eq_of_subset (hΛ : Λ ⊆ Cubes.shrink 1 (σ.region : Finset _)) (hΛR : Λ ⊆ C.cascadeStart hk σ.region σ.R)
    {Λ₀ Λ' : Finset (scaleGrid S.seqDom (n + 1)).Idx}
    (hset : ∀ z : Site C.size, C.toScales.emb z ∈ gset S.seqDom (n + 1) Λ' ↔ z ∈ (C.r (n + 1) hk).unionSites Λ) {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : (C.pi (n + 1) hk).unionSites X ⊆ (C.r (n + 1) hk).unionSites (Cubes.shrink 1 Λ)) (Ea Ed : Finset (C.pi (n + 1) hk).Idx → ℂ)
    (b V : Finset (scaleGrid S.seqDom n).Idx → ℂ) {T vR vW : Finset A.cubes.Idx → ℂ} (Aout : σ.outerBonds Λ → LieSpace S.P.hG)
    (hv : ∀ Y, IsConn Y → activityCentre A.cubes (stepGrid S.seqDom hj) Y = X →
      (∀ (Aout : σ.outerBonds Λ → LieSpace S.P.hG) (c : LBond (walkSeq S.seqDom n mw hmw hC)), cm c ∈ cubeSet A.cubes Y →
        A.dataOf S.size_eq (σ.outerBonds Λ) Aout c = 0) → T Y = 0 ∧ vR Y = 0 ∧ vW Y = 0) :
    S.stepPolymer Λ A Ea Ed Λ₀ Λ' b V T vR vW Aout X = Ea X + Ed X + (S.jacobianFactorPolymer X : ℂ) := by
  have h1 : A.remainderTerm (stepGrid S.seqDom hj) (A.outerPotential Λ₀ Λ' b V T) X = 0 := remainderTerm_outer_eq_zero A hΛ hX fun Y hY hYX h =>
    A.outerPotential_eq_zero (not_disjoint_gset A hset hX hY hYX) (hv Y hY hYX h).1
  have h2 : A.remainderTerm (stepGrid S.seqDom hj) vR X = 0 := remainderTerm_outer_eq_zero A hΛ hX fun Y hY hYX h => (hv Y hY hYX h).2.1
  have h3 : A.remainderTerm (stepGrid S.seqDom hj) vW X = 0 := remainderTerm_outer_eq_zero A hΛ hX fun Y hY hYX h => (hv Y hY hYX h).2.2
  unfold stepPolymer
  rw [h1, h2, h3, jacobianPolymer_eq_zero hΛR Aout hX, Complex.ofReal_zero, add_zero, add_zero, add_zero, add_zero]

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean

end
