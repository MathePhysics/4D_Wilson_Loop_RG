module

public import CoreLean.WilsonLoop.Core.StageCovariance
public import CoreLean.WilsonLoop.Core.StepMoveFieldLocality
public import CoreLean.WilsonLoop.Core.SupportReferenceFamily

/-!
# The sets of the coordinates of a stage of the operation `𝐑`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:stage-coordinates`) introduces the
coordinates of the fluctuation (`thm:fluctuation-coordinates`) at the stage `m` of the operation `𝐑`
of a small and old component `X`, on the scale `j = h + m`.  The set `𝖼'` is `𝖼(D_j)`, the set `𝖻'`
is `𝖻(D_j)`, and `𝖻'^* = D*_j`.  This file has these sets (`Label.stageCoordinateSets`) and the
geometry of the proof of the lemma.  By the passage from the `m`-th sequence to the `(m+1)`-th the
domain of the scale `j + 1` grows by `D_j`, to `Ω''_{j+1} = Ω_{j+1} ∪ D_j`
(`IsSmallOld.reducedΩ_eq_union_stageDomain`).  So `𝖼(D_j)` and `𝖻(D_j)` are the bonds of a step to
the domain `Ω''_{j+1}`, but for those which meet `Ω_{j+1}`; and the blocks of the bonds of `𝖼(D_j)`
do not meet `Ω_{j+1}`.  A stage is thus a part of a step of the order `j` of the `(m+1)`-th sequence
(`DomainSeq.IsPartOfStep`), and of this sequence localised to `X`, since
`D_j ⊂ W_j^{∼8} ⊂ Ω_{j+1}(X)`.  That `X` is a support of the localised sequences is
`HistoryTests.MinimiserSetting.stageSupport` (`Core/StageInvariance.lean`).

## Main definitions

* `CoreLean.WilsonLoop.Label.stageCoordinateSets`: the sets `𝖼(D_j)`, `𝖻(D_j)`, on the unit lattice
  of `T^{(j+1)}`.

## Main statements

* `CoreLean.WilsonLoop.Label.starBonds_stageCoordinateSets`: `𝖻'^* = D*_j`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.fine_stageCoordinateSets`: `𝖻' = 𝖻(D_j)`; the central bonds
  of the bonds of `𝖼(D_j)` are bonds of `𝖻(D_j)` (`IsSmallOld.centralBondAt_mem_stageFineBonds`).
* `CoreLean.WilsonLoop.Label.IsSmallOld.isPartOfStep_stageSeq`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.isPartOfStep_stageLocalSeq`: a stage is a part of a step of
  the `(m+1)`-th sequence, and of this sequence localised to `X`.

## References

* Core, `lem:stage-coordinates`(i), `def:preparatory-tests`, `def:successive-sequences`,
  `lem:preparatory-geometry`(iv), `def:coordinate-setting`, `thm:support`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx)

/-! ### The sets -/

include ℓ in
/-- The lattice `T^{(j)}`, `j < n`, is the unit lattice of `T^{(j+1)}`: it has `L` times as many
sites per side. -/
theorem cellNum_eq_of_lt {j : ℕ} (hj : j < n) : C.cellNum j = C.L * C.cellNum (j + 1) :=
  have := ℓ.ord_le
  (C.L_mul_cellNum_succ (by omega)).symm

/-- **The sets of the coordinates of a stage** (Core, `lem:stage-coordinates`(i)): `𝖼' = 𝖼(D_j)`, a
set of bonds of `T^{(j+1)}`, and `𝖻' = 𝖻(D_j)`, read on the unit lattice of `T^{(j+1)}`
(`Scales.coordinateSetsOf`; `IsSmallOld.fine_stageCoordinateSets`). -/
def stageCoordinateSets (j : ℕ) (hj : j < n) : CoordinateSets C.L (C.cellNum (j + 1)) :=
  C.coordinateSetsOf j (hj.trans_le ℓ.ord_le) (ℓ.stageFineBonds P X j hj)
    (ℓ.stageCoarseBonds P X j hj)

variable {ℓ P X}

@[simp]
theorem coarse_stageCoordinateSets (j : ℕ) (hj : j < n) :
    (ℓ.stageCoordinateSets P X j hj).coarse = ℓ.stageCoarseBonds P X j hj :=
  rfl

/-- **`𝖻'^* = D*_j`** (Core, `lem:stage-coordinates`(i)), on the unit lattice of `T^{(j+1)}`. -/
theorem starBonds_stageCoordinateSets (j : ℕ) (hj : j < n) :
    (ℓ.stageCoordinateSets P X j hj).starBonds =
      (ℓ.stageStarBonds P X j hj).map (C.unitBond j (hj.trans_le ℓ.ord_le)).toEmbedding :=
  C.starBonds_coordinateSetsOf _ _

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P X)
include hX

/-- **The central bonds of the bonds of `𝖼(D_j)` are bonds of `𝖻(D_j)`** (Core, the proof of
`lem:stage-coordinates`(i)): `D_j` and `Ω_{j+1}` are unions of cells of `T^{(j+1)}`. -/
theorem centralBondAt_mem_stageFineBonds {j : ℕ} {hj : j < n}
    {c : Fin 4 × Site (C.cellNum (j + 1))} (hc : c ∈ ℓ.stageCoarseBonds P X j hj) :
    C.centralBondAt j (hj.trans_le ℓ.ord_le) c ∈ ℓ.stageFineBonds P X j hj := by
  have hk := hj.trans_le ℓ.ord_le
  obtain ⟨h, h'⟩ := mem_stageCoarseBonds.1 hc
  exact mem_stageFineBonds.2 ⟨(Scales.centralBondAt_mem_bondsMeeting_iff
      ((hX.isUnion_stageDomain hj).of_dvd (C.cells_side_dvd_pi hk))).2 h,
    mt (Scales.centralBondAt_mem_bondsMeeting_iff (ℓ.toDomainSeq.isUnion_cells hk)).1 h'⟩

/-- **`𝖻' = 𝖻(D_j)`** (Core, `lem:stage-coordinates`(i)), on the unit lattice of `T^{(j+1)}`. -/
theorem fine_stageCoordinateSets (j : ℕ) (hj : j < n) :
    (ℓ.stageCoordinateSets P X j hj).fine =
      (ℓ.stageFineBonds P X j hj).map (C.unitBond j (hj.trans_le ℓ.ord_le)).toEmbedding := by
  refine union_eq_left.2 fun b hb ↦ ?_
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hb
  rw [← C.unitBond_centralBondAt (hn := hj.trans_le ℓ.ord_le)]
  exact mem_map_of_mem _ (hX.centralBondAt_mem_stageFineBonds hc)

/-- **The bonds of the blocks of the bonds of `𝖼(D_j)` do not meet `Ω_{j+1}`** (Core, the proof of
`lem:stage-coordinates`(i), "the blocks `B^1(c)` do not meet `Ω_{j+1}`"); so a bond of
`𝖿'` meets neither `Ω_{j+1}` nor `D_j`. -/
theorem notMem_bondsMeeting_of_mem_fixedBonds {j : ℕ} {hj : j < n}
    {b : Fin 4 × Site (C.L * C.cellNum (j + 1))}
    (hb : b ∈ (ℓ.stageCoordinateSets P X j hj).fixedBonds) :
    (C.unitBond j (hj.trans_le ℓ.ord_le)).symm b ∉
      C.bondsMeeting j (hj.trans_le ℓ.ord_le).le (ℓ.Ω (j + 1) ∪ ℓ.stageDomain P X j) := by
  obtain ⟨hbf, c, hc, hb₁, hb₂⟩ := hb
  have hk := hj.trans_le ℓ.ord_le
  have hΩ : (C.unitBond j hk).symm b ∉ C.bondsMeeting j hk.le (ℓ.Ω (j + 1)) :=
    Scales.mem_bondsWithin_compl.1 (Scales.unitBond_symm_mem_bondsWithin_of_blockPair
      (ℓ.toDomainSeq.isUnion_cells hk).compl
      (Scales.mem_bondsWithin_compl.2 ((mem_stageCoarseBonds (hj := hj)).1 hc).2) hb₁ hb₂)
  rw [Scales.bondsMeeting_union, mem_union]
  rintro (h | h)
  · exact hΩ h
  · refine hbf ?_
    rw [hX.fine_stageCoordinateSets, mem_map_equiv]
    exact mem_stageFineBonds.2 ⟨h, hΩ⟩

/-! ### A stage is a part of a step -/

/-- **A stage is a part of a step** of the order `j` of every sequence of domains whose domain of
the scale `j + 1` contains `D_j` and lies in `Ω_{j+1} ∪ D_j`, and whose domain of the scale `j + 2`
lies in `Ω_{j+1}`. -/
theorem isPartOfStep_of_subset {j : ℕ} (hj : j < n) {e : ℕ} {he : e ≤ C.mT} {R : ℕ}
    [NeZero R] (D : DomainSeq C.toScales e he R) (h₁ : ℓ.stageDomain P X j ⊆ D.Ω (j + 1))
    (h₂ : D.Ω (j + 1) ⊆ ℓ.Ω (j + 1) ∪ ℓ.stageDomain P X j) (h₃ : D.Ω (j + 2) ⊆ ℓ.Ω (j + 1)) :
    D.IsPartOfStep (hj.trans_le ℓ.ord_le) (ℓ.stageCoordinateSets P X j hj) where
  coarse_subset c hc := by
    obtain ⟨h, h'⟩ := (mem_stageCoarseBonds (hj := hj)).1 hc
    rw [D.layerBonds_eq_sdiff]
    exact mem_sdiff.2
      ⟨Scales.bondsMeeting_mono h₁ h, fun h'' ↦ h' (Scales.bondsMeeting_mono h₃ h'')⟩
  fine_subset b hb := by
    rw [hX.fine_stageCoordinateSets, mem_map_equiv] at hb
    exact (D.mem_fine_stepCoordinateSets_iff _).2
      (Scales.bondsMeeting_mono h₁ (mem_stageFineBonds.1 hb).1)
  notMem_of_mem_fixedBonds b hb h := hX.notMem_bondsMeeting_of_mem_fixedBonds hb
    (Scales.bondsMeeting_mono h₂ ((D.mem_fine_stepCoordinateSets_iff _).1 h))

/-- **The domain of the scale `j + 1` of the `(m+1)`-th sequence is `Ω_{j+1} ∪ D_j`**, `j = h + m`
(Core, the remark after `def:successive-sequences`): it is `Ω''_{j+1}`. -/
theorem stageSeq_succ_Ω_eq_union (hL : 28 ≤ C.L) (m : ℕ) :
    (hX.stageSeq hL (m + 1)).Ω (P.oldOrder n + m + 1) =
      ℓ.Ω (P.oldOrder n + m + 1) ∪ ℓ.stageDomain P X (P.oldOrder n + m) := by
  rw [stageSeq_Ω, stageΩ_succ_self, hX.reducedΩ_eq_union_stageDomain]

/-- The domain of the scale `j + 2` of the `(m+1)`-th sequence lies in `Ω_{j+1}`, `j = h + m`: it is
`Ω_{j+2}`. -/
theorem stageSeq_succ_Ω_add_two_subset (hL : 28 ≤ C.L) (m : ℕ) :
    (hX.stageSeq hL (m + 1)).Ω (P.oldOrder n + m + 2) ⊆ ℓ.Ω (P.oldOrder n + m + 1) := by
  rw [stageSeq_Ω, stageΩ_of_gt (by omega)]
  exact ℓ.Ω_succ_subset _

/-- **The stage `m` is a part of a step of the order `j = h + m` of the `(m+1)`-th sequence** (Core,
`lem:stage-coordinates`(i)): its domain of the scale `j + 1` is `Ω''_{j+1} = Ω_{j+1} ∪ D_j`. -/
theorem isPartOfStep_stageSeq (hL : 28 ≤ C.L) {m : ℕ} (hm : P.oldOrder n + m < n) :
    (hX.stageSeq hL (m + 1)).IsPartOfStep (hm.trans_le ℓ.ord_le)
      (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm) :=
  have e := hX.stageSeq_succ_Ω_eq_union hL m
  hX.isPartOfStep_of_subset hm _ (e ▸ subset_union_right) e.subset
    (hX.stageSeq_succ_Ω_add_two_subset hL m)

/-- **`D_j ⊂ Ω_{j+1}(X)`** (Core, `lem:preparatory-geometry`(iv)): `D_j ⊂ W_j^{∼8}`, for
`h ≤ j < n`, `M₁ ≤ M_c` and `M ≥ L² M_c`. -/
theorem stageDomain_subset_minimalDomain (hL : 28 ≤ C.L) {eMc M₁ : ℕ} (hM₁ : M₁ ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) {j : ℕ} (hhj : P.oldOrder n ≤ j) (hj : j < n) :
    ℓ.stageDomain P X j ⊆
      minimalDomain C.toScales eMc M₁ ((C.pi n ℓ.ord_le).unionSites X) (j + 1) :=
  (hX.stageDomain_subset_oldNbhd j).trans
    (hX.oldNbhd_subset_minimalDomain (by norm_num) hL hM₁ heMc hhj hj le_rfl)

/-- **The stage `m` is a part of a step of the order `j = h + m` of the `(m+1)`-th sequence
localised to `X`** (Core, `lem:stage-coordinates`(i) and its proof), the sequence of
`U^{(m+1)}_{n,X}`. -/
theorem isPartOfStep_stageLocalSeq (hL : 28 ≤ C.L) {G : GaugeGroup N} (𝔫 : StageNumbers C G)
    {m : ℕ} (hm : P.oldOrder n + m < n) :
    (hX.stageLocalSeq hL 𝔫 (m + 1)).IsPartOfStep (hm.trans_le ℓ.ord_le)
      (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm) := by
  have e := hX.stageSeq_succ_Ω_eq_union hL m
  refine hX.isPartOfStep_of_subset hm _ ?_ ((DomainSeq.localisedSeq_Ω_subset _).trans e.subset)
    ((DomainSeq.localisedSeq_Ω_subset _).trans (hX.stageSeq_succ_Ω_add_two_subset hL m))
  rw [stageLocalSeq, DomainSeq.localisedSeq_Ω_of_le hm, e]
  exact subset_inter subset_union_right (hX.stageDomain_subset_minimalDomain hL 𝔫.M₁_le
    𝔫.eMc_add_two_le (Nat.le_add_right _ _) hm)

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
