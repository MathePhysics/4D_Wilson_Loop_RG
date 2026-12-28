module

public import CoreLean.WilsonLoop.Core.CellCentreDistance
public import CoreLean.WilsonLoop.Core.StepBoundaryVanishing

@[expose] public section

/-!
# The terms of a step vanish at the polymers which do not meet the new region

Core, the proof of `thm:step-density`: "Every term on the right of `eq:new-boundary-term` vanishes unless `X` meets `Ω_{n+1}`."

* `ActStep.Em_eq_zero`: the functions `𝖤(X)` need a polymer which meets `Λ`.
* `FluctStep.detPolymer_eq_zero`: the terms `𝖤^d(X)` need a bond in `X`.
* `exists_site_of_meets`: a domain which meets a set of cubes of the next scale has a site of this set among the sites collected with it.
* `HistoryTests.BoundaryChangeStep.stepPolymer_eq_zero_of_disjoint`: `P(X) = 0`.
-/

open Finset MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit RetainedSmallField
open Contracted Contracted.Grid
open CoreLean.WilsonLoop (cubeSet stepGrid ef_mem_gset_iff)

variable {N : ℕ} [NeZero N]

/-- **The function `𝖤^ã(X)` vanishes** unless `X` meets `Λ`. -/
theorem ActStep.Em_eq_zero {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
    {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
    {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
    {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {Gm : Type*} {κ E₀ εV t : ℝ} (d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV t)
    (a : Pr → Fd N S n) (q : Quad (walkSeq S n mw hmw hC) N) (l : Pr) {X : Finset (scaleGrid S (n + 1)).Idx} (hX : X.Nonempty) (h : ¬ MeetsC Λ X) :
    A.Em d a q l X = 0 := by
  unfold ActStep.Em
  refine TreeGraph.EX_eq_zero _ _ fun h1 => ?_
  obtain ⟨c, hc⟩ := hX
  obtain ⟨Z, -, hZ⟩ := Finset.mem_sup.1 (Finset.mem_powerset.1 h1 hc)
  obtain ⟨h2, h3⟩ := Finset.mem_filter.1 Z.2
  obtain ⟨-, -, x, h4, h5⟩ := Finset.mem_filter.1 h2
  exact h ⟨x, gset_mono h3 h4, h5⟩

/-- **The terms `𝖤^d(W)` vanish** unless a bond of the fluctuation field starts in `W`. -/
theorem FluctStep.detPolymer_eq_zero {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
    {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
    {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) {Br : ℝ} (hBr : 1 ≤ Br)
    {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (h : ∀ x ∈ X.gs W, x ∉ 𝒢.Λ) : X.detPolymer hBr W = 0 := by
  unfold FluctStep.detPolymer WalkFamilies.Ed
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c hc => ?_)
  simp only [Finset.mem_filter] at hc
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨b, hb, he⟩ := (StepMap.mem_det_Sset X Br hBr c).1 h1
  exfalso
  have h3 : (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).ef (cm c) = levelPoint 𝒢.S n b.2 :=
    (BlockFormDirichlet.LayerBump.ef_initialFine (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) c).trans (congrArg (fun p => p.2.1) he).symm
  refine h _ (((X.pset Br hBr).mem_cen.1 h2).2 (kb_spec _ _ c).2) ?_
  rw [X.bs_eq] at hb
  exact Set.mem_of_eq_of_mem h3 hb.2.1

end WalkFamilies

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep

/-- **A domain which meets a set of cubes of the next scale**: a site of this set lies in a cube which is collected with the domain. -/
theorem exists_site_of_meets {S : SeqDom} {n : ℕ} (hj : n + 1 ≤ S.k) {Λ₀ : Finset (scaleGrid S (n + 1)).Idx} {Y : Finset (scaleGrid S n).Idx} (h : Meets Λ₀ Y) :
    ∃ z : Site (SequenceAverages.N0 S), S.ef z ∈ gset S (n + 1) Λ₀ ∧
      (stepGrid S hj).cubeOf z ∈ activityCentre (stepGrid S (Nat.le_of_succ_le hj)) (stepGrid S hj) Y := by
  obtain ⟨-, p, hpY, hpΛ⟩ := h
  obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.1 hpY
  obtain ⟨c', hc', hpc'⟩ := Set.mem_iUnion₂.1 hpΛ
  -- a cube of `π_n` in the cube `c'` which contains the common point
  have h1 := cell_eq_biUnion (gridSide_pos S S.mM n) (M := scaleCells S n) (Nat.pos_of_ne_zero (NeZero.ne _))
    ((scale_period S (Nat.le_of_succ_le hj)).symm.trans (mul_comm _ _)) (gridSide_succ S n) (gctr_lat S hj c')
  rw [h1] at hpc'
  obtain ⟨d, ⟨hd, hdc⟩, hpd⟩ := Set.mem_iUnion₂.1 hpc'
  obtain ⟨q, rfl⟩ := exists_gctr S (Nat.le_of_succ_le hj) hd
  have h2 : Contracted.Grid.Touch c q := touch_of_point (scaleGrid S n) (scale_period S (Nat.le_of_succ_le hj)) hpc hpd
  refine ⟨GridMaps.refSite (N := SequenceAverages.N0 S) S.L S.mM n q, ?_, ?_⟩
  · rw [ef_refSite]
    exact Set.mem_iUnion₂.2 ⟨c', hc', hdc⟩
  · have h3 : (stepGrid S (Nat.le_of_succ_le hj)).cubeOf (GridMaps.refSite (N := SequenceAverages.N0 S) S.L S.mM n q) = q := by
      have h4 := (ef_mem_gset_iff (Nat.le_of_succ_le hj) (X := {q})).1 (Set.mem_iUnion₂.2 ⟨q, Finset.mem_singleton_self q, refSite_mem_cell S n q⟩)
      exact Finset.mem_singleton.1 h4
    have h5 : (stepGrid S (Nat.le_of_succ_le hj)).side ∣ (stepGrid S hj).side := pow_dvd_pow _ (Nat.add_le_add_left n.le_succ _)
    refine mem_activityCentre.2 ⟨q, Cubes.mem_enlargeIter.2 ⟨c, hc, ?_⟩, ?_⟩
    · exact Cubes.near_iff.2 fun μ => (Cubes.near_iff.1 (Contracted.Grid.touch_iff_near_one.1 h2) μ).trans (by norm_num)
    · rw [← h3, parent_cubeOf h5, h3]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ}
  {ℓ : Label C n} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {Λ : Finset (C.r (n + 1) hk).Idx}

namespace HistoryTests.BoundaryChangeStep

omit [NeZero N] [CompactSpace G.carrier] in
/-- **A set of cubes of `π_{n+1}` which does not meet `Ω_{n+1}` does not touch the region `Λ`**, whose cubes touch no cube of `𝗋_{n+1}` outside `Ω_{n+1}`. -/
theorem not_meetsC_of_disjoint (hj : n + 1 ≤ S.seqDom.k) (hΛ : Λ ⊆ Cubes.shrink 1 (σ.region : Finset _)) {Λ' : Finset (scaleGrid S.seqDom (n + 1)).Idx}
    (hset : ∀ z : Site C.size, C.toScales.emb z ∈ gset S.seqDom (n + 1) Λ' ↔ z ∈ (C.r (n + 1) hk).unionSites Λ) {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : Disjoint ((C.pi (n + 1) hk).unionSites X) ((C.r (n + 1) hk).unionSites (σ.region : Finset _))) : ¬ MeetsC Λ' X := by
  rintro ⟨p, hpX, hpΛ⟩
  obtain ⟨c, hc, hpc⟩ := Set.mem_iUnion₂.1 hpX
  obtain ⟨c', hc', hpc'⟩ := Set.mem_iUnion₂.1 hpΛ
  have h1 : Cubes.Near 1 c c' := Contracted.Grid.touch_iff_near_one.1 (touch_of_point (scaleGrid S.seqDom (n + 1)) (scale_period S.seqDom hj) hpc hpc')
  -- the centres
  have h2 : ∀ d : (C.pi (n + 1) hk).Idx, (stepGrid S.seqDom hj).cubeOf (((C.pi (n + 1) hk).centre d).cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) = d := fun d =>
    (cubeOf_stepGrid (ℓ.step σ S.hLR).toDomainSeq hk _).trans (cubeOf_centre (g := C.pi (n + 1) hk) d)
  have h3 : (C.pi (n + 1) hk).centre c' ∈ (C.r (n + 1) hk).unionSites Λ := by
    refine (hset _).1 ?_
    have h4 : S.seqDom.ef (((C.pi (n + 1) hk).centre c').cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) = C.toScales.emb ((C.pi (n + 1) hk).centre c') :=
      ((ℓ.step σ S.hLR).toDomainSeq.ef_eq_emb _).trans (congrArg _ (Site.cast_cast_symm _ _))
    exact h4 ▸ (ef_mem_gset_iff hj).2 ((iff_of_eq (congrArg (· ∈ Λ') (h2 c'))).2 hc')
  have h5 : dinf ((C.pi (n + 1) hk).centre c') ((C.pi (n + 1) hk).centre c) ≤ (C.r (n + 1) hk).side := by
    refine ((C.pi (n + 1) hk).dinf_centre_centre c' c).le.trans ((Nat.mul_le_mul_left _ (dinf_le_iff.2 fun μ => Cubes.near_iff'.1 h1 μ)).trans ?_)
    rw [mul_one]
    exact Nat.le_of_dvd (C.r (n + 1) hk).odd_side.pos (C.pi_side_dvd_r hk)
  exact Finset.disjoint_left.1 hX (mem_unionSites.2 ((iff_of_eq (congrArg (· ∈ X) (cubeOf_centre (g := C.pi (n + 1) hk) c))).2 hc))
    (mem_unionSites_of_mem_shrink (unionSites_mono hΛ h3) h5)

variable {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ S.seqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))} [Fact (S.seqDom.IsWide ΩD)] (A : ActStep S.P.hG rM F hj hmw hC ΩD γ CD)

omit [CompactSpace G.carrier] in
/-- The sites near a domain lie in the cubes which are collected with it. -/
theorem mem_unionSites_of_dinf_cubeSet {X : Finset (C.pi (n + 1) hk).Idx} {Y : Finset A.cubes.Idx}
    (hY : activityCentre A.cubes (stepGrid S.seqDom hj) Y = X) {x : Site (SequenceAverages.N0 S.seqDom)} (hx : x ∈ cubeSet A.cubes Y) {z : Site C.size}
    (hz : dinf (x.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm) z ≤ C.L ^ n) : z ∈ (C.pi (n + 1) hk).unionSites X := by
  have h1 : A.cubes.side ∣ (stepGrid S.seqDom hj).side := pow_dvd_pow _ (Nat.add_le_add_left n.le_succ _)
  have h2 : dinf x (z.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) ≤ 3 * A.cubes.side := by
    have h3 := (dinf_cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 (x.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm) z).trans_le hz
    rw [Site.cast_symm_cast] at h3
    refine h3.trans ?_
    change C.L ^ n ≤ 3 * C.L ^ (C.eM + n)
    exact (Nat.pow_le_pow_right C.L_pos (Nat.le_add_left _ _)).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have h3 : (stepGrid S.seqDom hj).cubeOf (z.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ activityCentre A.cubes (stepGrid S.seqDom hj) Y :=
    mem_activityCentre.2 ⟨_, Cubes.mem_enlargeIter.2 ⟨_, hx, near_of_dinf_le_mul_side h2⟩, parent_cubeOf h1 _⟩
  have h4 : (stepGrid S.seqDom hj).cubeOf (z.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ (X : Finset (stepGrid S.seqDom hj).Idx) := hY ▸ h3
  exact mem_unionSites.2 ((iff_of_eq (congrArg (· ∈ X) (cubeOf_stepGrid (ℓ.step σ S.hLR).toDomainSeq hk z))).1 h4)

/-- **`P(X) = 0`** for a polymer `X` which does not meet `Ω_{n+1}` (Core, the proof of `thm:step-density`), if the potentials of the fields vanish at the domains at
whose bonds the outer fields vanish. -/
theorem stepPolymer_eq_zero_of_disjoint (hΛ : Λ ⊆ Cubes.shrink 1 (σ.region : Finset _)) {Λ₀ Λ' : Finset (scaleGrid S.seqDom (n + 1)).Idx}
    (hΛ₀ : gset S.seqDom (n + 1) Λ₀ = S.seqDom.Ω (n + 1)) {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : Disjoint ((C.pi (n + 1) hk).unionSites X) ((C.r (n + 1) hk).unionSites (σ.region : Finset _))) {Ea Ed : Finset (C.pi (n + 1) hk).Idx → ℂ}
    (hEa : Ea X = 0) (hEd : Ed X = 0) (b : Finset (scaleGrid S.seqDom n).Idx → ℂ) {V : Finset (scaleGrid S.seqDom n).Idx → ℂ} {T vR vW : Finset A.cubes.Idx → ℂ}
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG)
    (hv : ∀ Y, IsConn Y → activityCentre A.cubes (stepGrid S.seqDom hj) Y = X →
      (∀ (Aout : σ.outerBonds Λ → LieSpace S.P.hG) (c : LBond (walkSeq S.seqDom n mw hmw hC)), cm c ∈ cubeSet A.cubes Y →
        A.dataOf S.size_eq (σ.outerBonds Λ) Aout c = 0) → V Y = 0 ∧ T Y = 0 ∧ vR Y = 0 ∧ vW Y = 0) :
    S.stepPolymer Λ A Ea Ed Λ₀ Λ' b V T vR vW Aout X = 0 := by
  have h0 : ∀ Y, IsConn Y → activityCentre A.cubes (stepGrid S.seqDom hj) Y = X → V Y = 0 ∧ T Y = 0 ∧ vR Y = 0 ∧ vW Y = 0 := fun Y hY hYX =>
    hv Y hY hYX fun Aout c hc => by
      by_contra h
      obtain ⟨h1, -, h2⟩ := outerEnd_of_dataOf_ne_zero A hΛ Aout h
      exact Finset.disjoint_left.1 hX (mem_unionSites_of_dinf_cubeSet A hYX hc h2) h1
  have h1 : A.remainderTerm (stepGrid S.seqDom hj) (A.outerPotential Λ₀ Λ' b V T) X = 0 := A.remainderTerm_eq_zero _ fun Y hY hYX => by
    obtain ⟨hV, hT, -, -⟩ := h0 Y hY hYX
    have h2 : ¬ Meets Λ₀ Y := fun h => by
      obtain ⟨z, hz, hzY⟩ := exists_site_of_meets hj h
      obtain ⟨z, rfl⟩ := Site.cast_surjective (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 z
      rw [hΛ₀] at hz
      have h3 := (DomainSeq.ef_mem_toSeqDom_Ω _).1 hz
      have h4 : (stepGrid S.seqDom hj).cubeOf (z.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) ∈ (X : Finset (stepGrid S.seqDom hj).Idx) := hYX ▸ hzY
      refine Finset.disjoint_left.1 hX (mem_unionSites.2 ((iff_of_eq (congrArg (· ∈ X) (cubeOf_stepGrid (ℓ.step σ S.hLR).toDomainSeq hk z))).1 h4)) ?_
      rw [Site.cast_cast_symm] at h3
      exact (ℓ.step_Ω_succ σ S.hLR) ▸ h3
    unfold outerPotential
    rw [ite_eq_right fun h => h2 h.1, hV, hT, ite_self, add_zero, add_zero]
  have h2 : A.remainderTerm (stepGrid S.seqDom hj) vR X = 0 := A.remainderTerm_eq_zero _ fun Y hY hYX => (h0 Y hY hYX).2.2.1
  have h3 : A.remainderTerm (stepGrid S.seqDom hj) vW X = 0 := A.remainderTerm_eq_zero _ fun Y hY hYX => (h0 Y hY hYX).2.2.2
  have h4 : S.jacobianFactorPolymer X = 0 := by
    unfold jacobianFactorPolymer centralPolymer
    refine Finset.sum_eq_zero fun c hc => ?_
    simp only [Finset.mem_filter] at hc
    obtain ⟨hc, rfl⟩ := hc
    exfalso
    have h5 : ∀ x ∈ C.bondCells hk c, x ∉ (C.r (n + 1) hk).unionSites (σ.region : Finset _) := fun x hx =>
      Finset.disjoint_left.1 hX (CubeSystem.bondCells_subset_unionSites_jacobianCubes C hk c hx)
    have h6 : c ∈ C.bondsMeeting (n + 1) hk ((ℓ.step σ S.hLR).Ω (n + 1)) := hc
    rw [ℓ.step_Ω_succ σ S.hLR] at h6
    rcases Scales.mem_bondsMeeting.1 h6 with h7 | h7
    · exact h5 _ (Scales.mem_bondCells.2 (Or.inl (cubeOf_centre (g := C.cells (n + 1) hk) _))) h7
    · exact h5 _ (Scales.mem_bondCells.2 (Or.inr (cubeOf_centre (g := C.cells (n + 1) hk) _))) h7
  unfold stepPolymer
  rw [h1, h2, h3, h4, jacobianPolymer_eq_zero_of_disjoint Aout hX, hEa, hEd, Complex.ofReal_zero]
  simp only [add_zero]

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean

end
