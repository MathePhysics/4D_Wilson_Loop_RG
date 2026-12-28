module

public import CoreLean.WilsonLoop.Core.StepReadSets
public import CoreLean.WilsonLoop.Core.StepFamilyUncut

@[expose] public section

/-!
# The sets of the seven terms of a step

Core, `def:component-weight`(iii), `def:other-terms`(ii), and the proof of `thm:step-density`. The seven terms of the numbers `P(X)` of a step read the pair, the rotation, and the
boundary field on sets which belong to the walks and to the averages. This file fixes one choice of the sets for all the terms: the sites `Y` of the support `X^♮` of the new boundary
term, the sites `W` of the support of the label, the zone `Y_♯` of the cubes of `π_n` which meet or touch `X^♮`, the sets `Y_t`, `Y_s` of the bounds of an argument, the
outer bonds `B_o`, and the bonds `R_b` at which the term reads the boundary field.

* `HistoryTests.BoundaryChangeStep.TermSets`: the statements on the sets which the seven terms ask for.
* `HistoryTests.BoundaryChangeStep.termSets`: they hold for this choice.
* `HistoryTests.BoundaryChangeStep.outerRecs_layer`: an outer bond starts in the layer `n` or `n + 1`, or outside `Ω₁` for `n = 0`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq PairConcrete GridMaps
open WalkFamilies.ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}
  {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk}

namespace HistoryTests.BoundaryChangeStep

section Choice

variable (S : H.BoundaryChangeStep eM₁ R₂ σ)

/-- The sites of the support `X^♮` of the new boundary term with the domain `X`, the width `0`, and the range `k`, on the lattice of the step. -/
def termSites (k : ℕ) (X : Finset (C.pi (n + 1) hk).Idx) : Finset (Site (SequenceAverages.N0 S.seqDom)) :=
  ((ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X).image (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0)

/-- The sites of the support of the new label, on the lattice of the step. -/
def labelSites : Finset (Site (SequenceAverages.N0 S.seqDom)) := (ℓ.step σ S.hLR).support.image (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0)

/-- The bonds at which the new boundary term reads the boundary field, on the lattice of the step; `Sb i` are the bonds of the boundary field of the scale `i`. -/
def readRecs (Sb : ℕ → Set (Fin 4 × Site C.size)) (k : ℕ) (X : Finset (C.pi (n + 1) hk).Idx) (i : Fin (n + 1)) : Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom)) :=
  {e | (e.1, e.2.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ∈ ((ℓ.step σ S.hLR).boundaryGeometry (n + 1) hk).reachBondsIn Sb 0 k X (i + 1)}

/-- The outer bonds of the step; they carry the field of the scale `n + 1`. -/
def outerRecs (Λ : Finset (C.r (n + 1) hk).Idx) {mw : ℕ} (hmw : mw ≤ (oldSeq S.seqDom n).mM) (hC : RetainedBaseCells (oldSeq S.seqDom n) mw) (i : Fin (n + 1)) :
    Set (Fin 4 × Site (SequenceAverages.N0 S.seqDom)) :=
  {e | (i : ℕ) = n ∧ ∃ b ∈ bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ), fineRec hmw hC b = e}

/-- The zone of the bounds of the arguments of the term: the cubes of `π_n` which meet `X^♮`. The support `X^♮` is a union of cubes of `π_{n+1}`, so that the sites of the zone
are the sites of `X^♮`. -/
def boundZone (k : ℕ) (X : Finset (C.pi (n + 1) hk).Idx) : Set (Tor (ellT S.seqDom.L S.seqDom.mT)) := readZone (S := S.seqDom) hk.le (S.termSites k X : Set _)

variable {S} in
omit [NeZero N] [CompactSpace G.carrier] in
theorem mem_termSites {k : ℕ} {X : Finset (C.pi (n + 1) hk).Idx} {x : Site (SequenceAverages.N0 S.seqDom)} :
    x ∈ S.termSites k X ↔ x.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X :=
  Finset.mem_image.trans ⟨fun ⟨z, hz, h⟩ => by rw [← h, Site.cast_symm_cast]; exact hz, fun h => ⟨_, h, Site.cast_cast_symm _ _⟩⟩

variable {S} in
omit [NeZero N] [CompactSpace G.carrier] in
theorem mem_labelSites {x : Site (SequenceAverages.N0 S.seqDom)} : x ∈ S.labelSites ↔ x.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (ℓ.step σ S.hLR).support :=
  Finset.mem_image.trans ⟨fun ⟨z, hz, h⟩ => by rw [← h, Site.cast_symm_cast]; exact hz, fun h => ⟨_, h, Site.cast_cast_symm _ _⟩⟩

end Choice

variable {S : H.BoundaryChangeStep eM₁ R₂ σ} {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ S.seqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S.seqDom n).mM}
  {hC : RetainedBaseCells (oldSeq S.seqDom n) mw} {γ CD : ℝ} [Fact (S.seqDom.IsWide S.seqDom.collarDomain)] {Λ : Finset (C.r (n + 1) hk).Idx}

/-- **The statements on the sets which the seven terms of the numbers `P(X)` ask for**: the sites which the walks read are readable in the zone `Y_♯`; the sites at which the terms
depend on the pair lie in `Y ∩ W`, and the bonds at which they depend on the boundary field in `R_b`; the supports of the uncut walks lie in `Ω_n` and in the sets of the bounds. -/
structure TermSets (A : ActStep hG rM F hj hmw hC S.seqDom.collarDomain γ CD) (Λ : Finset (C.r (n + 1) hk).Idx) (rr : ℝ) (m : ℕ) (hg' : C.eM + n ≤ C.mT + C.k)
    (X : Finset (C.pi (n + 1) hk).Idx) (Y W : Finset (Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC)))) (Ysh Yt Ys : Set (Tor (ellT S.seqDom.L S.seqDom.mT)))
    (Bo Rb : Set (Fin 4 × Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC)))) : Prop where
  /-- The outer bonds. -/
  outer : ∀ b ∈ bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ), fineRec hmw hC b ∈ Bo
  /-- The inner integral. -/
  near_read : IsReadable S.seqDom Ysh (A.nearX (S.innerSet Λ) rr X)
  near_mem : ∀ y ∈ A.nearX (S.innerSet Λ) rr X ∩ walkZone A.hD F.RW, y ∈ Y ∩ W
  near_bonds : ∀ b ∈ bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ), b ∈ S.castBonds S.boundaryBonds →
    (fineRec hmw hC b).2 ∈ A.nearX (S.innerSet Λ) rr X ∩ walkZone A.hD F.RW → fineRec hmw hC b ∈ Rb
  /-- The potentials with the domain `Y'`. -/
  cube_read : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes (stepGrid S.seqDom hj) Y' = X → IsReadable S.seqDom Ysh (CoreLean.WilsonLoop.cubeSet A.cubes Y')
  cube_mem : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes (stepGrid S.seqDom hj) Y' = X →
    (∀ y ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW, y ∈ Y ∩ W) ∧
      ∀ b ∈ bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ), b ∈ S.castBonds S.boundaryBonds →
        (fineRec hmw hC b).2 ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW → fineRec hmw hC b ∈ Rb
  cube_inner : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes (stepGrid S.seqDom hj) Y' = X →
    ∀ μ x, x ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW → x + unit _ μ ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y' ∩ walkZone A.hD F.RW →
      IsInteriorBond (walkSeq S.seqDom n mw hmw hC) ((Y ∩ W : Finset _) : Set _) μ x
  /-- The uncut walks. -/
  uncut : ∀ Y' ∈ Cubes.domains A.cubes.num, CubeGrid.activityCentre A.cubes (stepGrid S.seqDom hj) Y' = X →
    ∀ (Sb : Set (Bd S.seqDom n)) (ι : A.outerI Sb) (X' : S.Comp), (A.outerω Sb ι).X ⊆ S.compRegion m X' → (A.outerω Sb ι).X ⊆ CoreLean.WilsonLoop.cubeSet A.cubes Y' →
      (DomainSeq.walkSupport (ℓ.step σ S.hLR).toDomainSeq hg' (A.outerω Sb ι).X ⊆ (ℓ.step σ S.hLR).toDomainSeq.Ω n ∧
        C.toTorus (DomainSeq.walkSupport (ℓ.step σ S.hLR).toDomainSeq hg' (A.outerω Sb ι).X) ⊆ Yt ∧
          C.toTorus (DomainSeq.walkSupport (ℓ.step σ S.hLR).toDomainSeq hg' (A.outerω Sb ι).X) ⊆ Ys ∧
            ∀ z ∈ DomainSeq.walkSupport (ℓ.step σ S.hLR).toDomainSeq hg' (A.outerω Sb ι).X, ∀ μ ν,
              LatticePaths.PlaqIn (RetainedSmallField.fineSet S.seqDom Ys) μ ν (z.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0)) ∧
        ∀ z ∈ DomainSeq.walkSupport (ℓ.step σ S.hLR).toDomainSeq hg' (A.outerω Sb ι).X, z.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 ∈ Y ∩ W
  /-- The determinant and the Jacobian of the coordinates of a coarse bond: their walks stay in the interior of `X`. -/
  det_read : IsReadable S.seqDom Ysh (WalkFamilies.Xminus (walkSeq S.seqDom n mw hmw hC) (gset S.seqDom (n + 1) X))
  det_mem : ∀ y : Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC)), S.seqDom.ef y ∈ gset S.seqDom (n + 1) X → y ∈ walkZone A.hD F.RW → y ∈ Y ∩ W
  jac_mem : ∀ c : Bd S.seqDom (n + 1), c ∈ cO S.seqDom n → PairTerms.Xc S.seqDom n (levelPoint S.seqDom (n + 1) c.2) = gset S.seqDom (n + 1) X →
    ∀ x ∈ jacBox S.seqDom n (cm (hS S.seqDom) S.seqDom.mT S.seqDom.k n c), x ∈ Y ∩ W
  /-- The Jacobian of the change of the boundary field. -/
  field_mem : ∀ u ∈ S.jacobianBonds X, S.unitRec u ∈ Bo ∧ (S.unitRec u).2 ∈ Y ∧ S.unitRec u ∈ Rb

/-- **The choice of the sets has the properties which the seven terms ask for.** The numbers: `r` with the reach of the kernels is at most `t` units of the scale `n`, and `t + 1` of
them are at most `k` sides of a cube of `π_{n+1}`; the walks are short against `M`; and the components have neighbourhoods of `m ≤ R_{n+1} - 2` layers. -/
theorem termSets (A : ActStep hG rM F hj hmw hC S.seqDom.collarDomain γ CD) (hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R) (hΛ1 : Λ ⊆ Cubes.shrink 1 (σ.region : Finset _))
    (hnew : σ.newΛ = Λ) {rr : ℝ} {t k m : ℕ} (hr : rr + diamC (walkSeq S.seqDom n mw hmw hC) F.RW ≤ t) (ht1 : 1 ≤ t) (ht : t + 1 ≤ k * (C.M * C.L)) (hm : m + 2 ≤ C.R (n + 1))
    (hg' : C.eM + n ≤ C.mT + C.k) (hMw : (24 + 2 * F.RW) * C.L ^ mw * C.L ≤ C.L ^ C.eM) (hL6 : 6 ≤ C.L) (hM2 : 2 * C.L ≤ C.L ^ C.eM)
    {Sb : ℕ → Set (Fin 4 × Site C.size)} (hSb : Sb (n + 1) = (ℓ.step σ S.hLR).boundaryBonds (n + 1)) (X : Finset (C.pi (n + 1) hk).Idx) :
    S.TermSets A Λ rr m hg' X (S.termSites k X) S.labelSites (S.boundZone k X)
      (tilde S.seqDom (gridSide S.seqDom (S.seqDom.L ^ S.seqDom.mM) n) (S.boundZone k X) ∩ latSupport S.seqDom (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' ((ℓ.step σ S.hLR).support : Set _)))
      (S.boundZone k X ∩ latSupport S.seqDom (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' ((ℓ.step σ S.hLR).support : Set _)))
      (S.outerRecs Λ hmw hC (Fin.last n)) (S.readRecs Sb k X (Fin.last n)) := by
  have hM2' : 2 ≤ C.L ^ C.eM := le_trans (by omega) hM2
  have hM3 : 3 ≤ C.L ^ C.eM := le_trans (by omega) hM2
  have hRM : 4 * C.L ≤ S.seqDom.R * C.L ^ C.eM := show 4 * C.L ≤ 27 * C.L ^ C.eM by omega
  have hmem : ∀ {y : Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))}, y.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X →
      y.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (ℓ.step σ S.hLR).support → y ∈ (S.termSites k X ∩ S.labelSites : Finset (Site (SequenceAverages.N0 S.seqDom))) :=
    fun h1 h2 => Finset.mem_inter.2 ⟨mem_termSites.2 h1, mem_labelSites.2 h2⟩
  have hread : ∀ {V : Set (Site (SequenceAverages.N0 S.seqDom))}, (∀ y ∈ V, ∀ z : Site (SequenceAverages.N0 S.seqDom), dinf z y ≤ 1 →
      z.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X) →
      IsReadable S.seqDom (S.boundZone k X) V := fun h => isReadable_readZone (S := S.seqDom) hk.le fun y hy z hz => Finset.mem_coe.2 (mem_termSites.2 (h y hy z hz))
  have hset : ∀ {x : Site (SequenceAverages.N0 S.seqDom)}, S.seqDom.ef x ∈ gset S.seqDom (n + 1) X →
      x.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X := fun hx =>
    ((ℓ.step σ S.hLR).mem_boundarySupport).2 (Or.inl (cast_mem_unionSites_of_mem_gset hj hx))
  have hzone : ∀ {x : Site (SequenceAverages.N0 (walkSeq S.seqDom n mw hmw hC))}, x ∈ walkZone A.hD F.RW → x.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (ℓ.step σ S.hLR).support :=
    fun {x} hx => (ℓ.step σ S.hLR).mem_support_of_dinf_walkZone (Nat.succ_pos n) hk.le hMw hL6 hx
      ((congrArg (fun q => dinf q x) (Site.cast_cast_symm (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 x)).trans_le ((dinf_self x).trans_le (Nat.zero_le _)))
  have hnear := fun {y} (hy : y ∈ A.nearX (S.innerSet Λ) rr X) {z} (hz : dinf z y ≤ 1) => mem_boundarySupport_of_mem_nearX (A := A) hΛ1 hnew hr ht hy hz
  have h01 : ∀ y : Site (SequenceAverages.N0 S.seqDom), dinf y y ≤ 1 := fun y => (dinf_self y).trans_le (Nat.zero_le 1)
  have hbd : ∀ b ∈ S.castBonds S.boundaryBonds, ∀ p ∈ (C.pi (n + 1) hk).unionSites X, dinf p ((fineRec hmw hC b).2.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm) ≤ t * C.L ^ n →
      fineRec hmw hC b ∈ S.readRecs Sb k X (Fin.last n) := fun b hb p hp hd => fineRec_mem_reachBondsIn (hmw := hmw) (hC := hC) hΛ hnew ht hSb hb hp hd
  -- the sites of the domains which are collected into `X`
  have hcube : ∀ {Y' : Finset A.cubes.Idx}, CubeGrid.activityCentre A.cubes (stepGrid S.seqDom hj) Y' = X → ∀ {y z : Site (SequenceAverages.N0 S.seqDom)},
      y ∈ CoreLean.WilsonLoop.cubeSet A.cubes Y' → dinf z y ≤ 1 → z.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (C.pi (n + 1) hk).unionSites X := fun hY' y z hy hz =>
    cast_mem_unionSites_of_dinf (hj := hj) hY'.le (y := y) hy (hz.trans (Nat.mul_pos (by norm_num) (stepGrid S.seqDom (Nat.le_of_succ_le hj)).side_pos))
  have hsupp : ∀ {y : Site C.size}, y ∈ (C.pi (n + 1) hk).unionSites X → y ∈ (ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X := fun h =>
    ((ℓ.step σ S.hLR).mem_boundarySupport).2 (Or.inl h)
  refine ⟨fun b hb => ⟨rfl, b, hb, rfl⟩, hread fun y hy z hz => hnear hy hz, fun y hy => hmem (hnear hy.1 (h01 y)) (hzone hy.2), fun b _ hb hy => ?_, fun Y' _ hY' => hread fun y hy z hz => hsupp (hcube hY' hy hz),
    fun Y' _ hY' => ⟨fun y hy => hmem (hsupp (hcube hY' hy.1 (h01 y))) (hzone hy.2), fun b _ hb hy => ?_⟩, fun Y' _ hY' μ x hx _ => ?_, fun Y' _ hY' Sb' ι X' h1 h2 => ?_,
    hread fun y hy z hz => hset (ef_mem_gset_of_mem_Xminus (S := S.seqDom) hj ((Nat.succ_pos n).trans_le hj) hy hz), fun y hy hz => hmem (hset hy) (hzone hz),
    fun c hc hX x hx => ?_, fun u hu => ?_⟩
  · obtain ⟨p, hp, hd⟩ := exists_dinf_le_of_mem_nearX (A := A) hr hy.1
    exact hbd b hb p hp hd
  · exact hbd b hb _ (hcube hY' hy.1 (h01 _)) ((dinf_self _).trans_le (Nat.zero_le _))
  · exact isInteriorBond_of_mem_walkZone (k := k) hMw hL6 hM2' hY'.le (fun z h1 h2 =>
      Finset.mem_coe.2 (Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩)) hx.1 hx.2 μ
  · obtain ⟨k1, k2⟩ := walkSupport_spec (k := k) hMw hL6 hM2' hm hY'.le hg' h1 (A.outerω Sb' ι).X_sub_walkZone fun y hy => h2 hy
    have k0 : ∀ z ∈ DomainSeq.walkSupport (ℓ.step σ S.hLR).toDomainSeq hg' (A.outerω Sb' ι).X, dinf z z ≤ 2 := fun z _ => (dinf_self z).trans_le (Nat.zero_le 2)
    have k3 := toTorus_subset_zones (D := (ℓ.step σ S.hLR).toDomainSeq) hk.le (Z := (S.termSites k X : Set _)) (W₀ := (ℓ.step σ S.hLR).support)
      fun z hz => ⟨Finset.mem_coe.2 (Finset.mem_image_of_mem _ (k2 z hz z (k0 z hz)).1), (k2 z hz z (k0 z hz)).2⟩
    have k4 : ∀ y : Site C.size, y ∈ (ℓ.step σ S.hLR).boundarySupport (n + 1) hk 0 k X → y ∈ (ℓ.step σ S.hLR).support → S.seqDom.ef (y.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0) ∈
        S.boundZone k X ∩ latSupport S.seqDom (Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' ((ℓ.step σ S.hLR).support : Set _)) := fun y m1 m2 =>
      ef_mem_readZone_inter (D := (ℓ.step σ S.hLR).toDomainSeq) hk.le (Finset.mem_coe.2 (Finset.mem_image_of_mem _ m1)) m2
    exact ⟨⟨k1, k3.1, k3.2, fun z hz => plaqIn_of_near_two (D := (ℓ.step σ S.hLR).toDomainSeq) fun y hy => k4 y (k2 z hz y hy).1 (k2 z hz y hy).2⟩,
      fun z hz => Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ (k2 z hz z (k0 z hz)).1, Finset.mem_image_of_mem _ (k2 z hz z (k0 z hz)).2⟩⟩
  · obtain ⟨k1, k2⟩ := S.jacBox_spec (k := k) hj hM2 hM3 hRM hc hX hx
    exact hmem k1 k2
  · obtain ⟨-, hb, hX⟩ := Finset.mem_filter.1 hu
    have cc : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (h3 : a = c) (x : Site a), (x.cast h1).cast h2 = x.cast h3 := by
      rintro _ _ _ rfl rfl _ _
      rfl
    obtain ⟨b, hbu⟩ : ∃ b, b = C.bondOfUnitBond n hk S.unitBonds u := ⟨_, rfl⟩
    rw [← hbu] at hb hX
    have e : S.unitRec u = fineRec hmw hC (b.1, b.2.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le)) := by
      unfold unitRec
      rw [← hbu]
      exact Prod.ext rfl ((ℓ.step σ S.hLR).toDomainSeq.ups_cast hk.le b.2).symm
    have hb' : ((b.1, b.2.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le)) : Bd S.seqDom n) ∈ S.castBonds S.boundaryBonds := by
      have k : (b.1, (b.2.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le)).cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le).symm) = b :=
        Prod.ext rfl (Site.cast_symm_cast _ _)
      exact Set.mem_of_eq_of_mem (s := S.boundaryBonds) k hb
    have ho : ((b.1, b.2.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le)) : Bd S.seqDom n) ∈ bondsOf (S := S.seqDom) S.size_eq (σ.outerBonds Λ) := by
      have k : (b.1, (b.2.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le)).cast S.size_eq) = C.unitBond n hk b := Prod.ext rfl (cc _ _ _ _)
      have k' : C.unitBond n hk b ∈ σ.outerBonds Λ := Label.unitBond_mem_unitStarBondsOut_of_mem_stepBoundaryBonds σ S.hLR hΛ hb
      exact Set.mem_of_eq_of_mem (s := (σ.outerBonds Λ : Set _)) k k'
    have hp : bondSite (σ := σ) b ∈ (C.pi (n + 1) hk).unionSites X := mem_unionSites.2 (hX ▸ Finset.mem_singleton_self _)
    -- the bond starts within one spacing of the site by which it is attached to `X`
    have hd : dinf (bondSite (σ := σ) b) ((C.cells n hk.le).centre b.2) ≤ t * C.L ^ n := by
      refine le_trans ?_ (Nat.le_mul_of_pos_left (C.L ^ n) ht1)
      unfold bondSite
      split_ifs
      · exact (dinf_self _).trans_le (Nat.zero_le _)
      · rw [dinf_comm]
        exact dinf_centre_add_unit_le (g := C.cells n hk.le) b.2 b.1
    have h1 := hbd _ hb' _ hp ((congrArg (dinf (bondSite (σ := σ) b)) ((congrArg (fun q => Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm q)
      ((ℓ.step σ S.hLR).toDomainSeq.ups_cast hk.le b.2)).trans (Site.cast_symm_cast _ _))).trans_le hd)
    rw [e]
    refine ⟨⟨rfl, _, ho, rfl⟩, ?_, h1⟩
    exact mem_termSites.2 ((ℓ.step σ S.hLR).reachBondsIn_subset_boundaryBondsIn (n + 1) hk Sb 0 k X (n + 1) h1).2.1

omit [Fact (S.seqDom.IsWide S.seqDom.collarDomain)] in
/-- **The layer in which an outer bond starts**, for the layers of the rotations of the new terms: its first end lies in `Ω_{n+1}` off `Λ_{n+1}^{∼-1}` or in the layer `n`, and for
`n = 0` it can lie outside `Ω₁`. An outer bond does not have both ends in `Λ_{n+1}`. -/
theorem outerRecs_layer (hΛ : σ.newΛ = Λ) {i : Fin (n + 1)} {e : Fin 4 × Site (SequenceAverages.N0 S.seqDom)} (he : e ∈ S.outerRecs Λ hmw hC i) :
    ∃ m, 1 ≤ m ∧ n ≤ m ∧ m ≤ n + 1 ∧ (e.2.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∈ (ℓ.step σ S.hLR).rotationLayers (n + 1) hk m ∨ m = 1) ∧
      e.2.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm ∉ (ℓ.step σ S.hLR).rotationLayers (n + 1) hk (m + 1) := by
  obtain ⟨-, ⟨μ, y'⟩, hb, rfl⟩ := he
  obtain ⟨y, rfl⟩ := Site.cast_surjective ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le) y'
  have cc : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (h3 : a = c) (x : Site a), (x.cast h1).cast h2 = x.cast h3 := by
    rintro _ _ _ rfl rfl _ _
    rfl
  have hx : (fineRec hmw hC ((μ, y.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le)) : Bd S.seqDom n)).2.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm = (C.cells n hk.le).centre y :=
    (congrArg (fun q => Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0.symm q) ((ℓ.step σ S.hLR).toDomainSeq.ups_cast hk.le y)).trans (Site.cast_symm_cast _ _)
  have hb' : C.unitBond n hk (μ, y) ∈ σ.outerBonds Λ :=
    Set.mem_of_eq_of_mem (s := (σ.outerBonds Λ : Set _)) (show C.unitBond n hk (μ, y) = (μ, (y.cast ((ℓ.step σ S.hLR).toDomainSeq.cellNum_eq_nn hk.le)).cast S.size_eq) from
      Prod.ext rfl (cc _ _ _ _).symm) hb
  have h1 : (μ, y) ∈ C.bondsMeeting n hk.le ((ℓ.step σ S.hLR).Ω (n + 1)) := by
    rw [ℓ.step_Ω_succ]
    exact (Scales.mem_stepStarBonds.1 (Scales.mem_unitStarBondsOut.1 hb').1).1
  have hlay : ∀ m ≤ n + 1, (ℓ.step σ S.hLR).rotationLayers (n + 1) hk m = (ℓ.step σ S.hLR).Ω m := fun m hm => ite_eq_left hm
  have htop : (C.cells n hk.le).centre y ∉ (ℓ.step σ S.hLR).rotationLayers (n + 1) hk (n + 1 + 1) := by
    rw [show (ℓ.step σ S.hLR).rotationLayers (n + 1) hk (n + 1 + 1) = (ℓ.step σ S.hLR).innerΛ (n + 1) hk from ite_eq_right (Nat.not_succ_le_self _)]
    intro h2
    have h3 : (C.cells n hk.le).centre y ∈ (C.r (n + 1) hk).unionSites (Cubes.shrink 1 Λ) := by
      rwa [Label.innerΛ, Label.step_Λ_succ, hΛ, CubeGrid.shrinkSites, CubeGrid.inner_unionSites] at h2
    refine (Scales.mem_unitStarBondsOut.1 hb').2 (Scales.mem_bondsWithin.2 ⟨CubeGrid.mem_unionSites_of_mem_shrink h3 (by rw [dinf_self]; exact Nat.zero_le _),
      CubeGrid.mem_unionSites_of_mem_shrink h3 ((dinf_centre_add_unit_le (g := C.cells n hk.le) y μ).trans pow_le_r_side)⟩)
  rw [hx]
  by_cases h2 : (C.cells n hk.le).centre y ∈ (ℓ.step σ S.hLR).Ω (n + 1)
  · exact ⟨n + 1, Nat.succ_pos n, n.le_succ, le_rfl, Or.inl ((hlay _ le_rfl).symm ▸ h2), htop⟩
  · have h3 := (Scales.mem_bondsMeeting.1 h1).resolve_left h2
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      exact ⟨1, le_rfl, Nat.zero_le _, le_rfl, Or.inr rfl, htop⟩
    · refine ⟨n, h0, le_rfl, n.le_succ, Or.inl ?_, (hlay _ le_rfl).symm ▸ h2⟩
      rw [hlay n n.le_succ]
      by_contra h4
      have h5 : 27 * C.L ^ C.eM * C.L ^ n + 1 ≤ dinf ((C.cells n hk.le).centre y) ((C.cells n hk.le).centre (y + unit _ μ)) - 1 :=
        (ℓ.step σ S.hLR).toDomainSeq.sep n h0 hk _ (Finset.mem_compl.2 h4) _ h3
      have h6 : dinf ((C.cells n hk.le).centre y) ((C.cells n hk.le).centre (y + unit _ μ)) ≤ C.L ^ n := dinf_centre_add_unit_le (g := C.cells n hk.le) y μ
      have h7 : C.L ^ n ≤ 27 * C.L ^ C.eM * C.L ^ n := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos C.L_pos _))
      exact Nat.not_succ_le_self _ ((Nat.succ_le_succ h7).trans (h5.trans ((Nat.sub_le _ 1).trans h6)))

end HistoryTests.BoundaryChangeStep

end CoreLean.WilsonLoop

end
