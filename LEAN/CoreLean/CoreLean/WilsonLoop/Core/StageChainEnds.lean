module

public import CoreLean.WilsonLoop.Core.ComponentHaarBlock
public import CoreLean.WilsonLoop.Core.StageChainBonds
public import CoreLean.WilsonLoop.Core.StageChainChangeOfVariables

/-!
# The ends of the chain of the stages: the old fields and the variables of the integral

The stages `j = h, …, n - 1` of the operation `𝐑` on a small and old component `X` are the steps of
a chain (`Core/StageChainStep.lean`), from the variables of the level `n` down to those of the level
`h`.  This file identifies the two ends of the chain with the objects of the integral `𝐓'_n(X)` of
the component (Core, `thm:r-operation`(v), `lem:stage-coordinates`).

* **The level `h`: the old fields.**  At the level `h` the variables are the fields of the stages
  which the later stages did not take: `𝖻(D_h)`, and `𝖻(D_j) \ 𝖼(D_{j-1})` for `h < j < n`.  By
  the geometry of the stages these are the bonds of `𝖻(D_j)` with an end in `Ω_j`, `h ≤ j < n`
  (`IsSmallOld.stageChainBonds_oldOrder`): the data `V_j` of the label there
  (`def:successive-sequences`(ii)), which are Haar distributed in the reference measure `τ_X` of the
  component (`DensityTerm.ComponentForm.HaarBlock` on `stageHaarIndex`).  So the old fields of `X`
  are the variables of the level `h` and the rest of the factor, and `τ_X` is the product of their
  measures (`HaarBlock.stageOldFieldsEquiv`).
* **The level `n`: the variables of the integral.**  At the level `n` the variables are the averages
  which no stage writes, `𝖼(D_j) \ 𝖻(D_{j+1})` and all of `𝖼(D_{n-1})`, and the coordinates `B_j`
  on `D*_j` (`stageChainBonds_self_succ`, `stageChainStars_self`).  The slab of `X`, on which the
  integral fixes the field `V_n` (`ComponentIntegral.IsOverSlab`), lies in `𝖼(D_{n-1})`
  (`IsSmallOld.slabBonds_subset_stageCoarseBonds`), so these variables are the field on the slab and
  the others (`IsSmallOld.stageSlabEquiv`).

In these coordinates the composite of the stages carries the product of the Haar measure on the
slab and of the measures of the other variables of the level `n` to the product Haar measure of the
data of the stages (`IsStageNumbers.isChangeOfVariables_stageChain_slab`).

## Main definitions

* `CoreLean.WilsonLoop.Label.stageHaarIndex`, `Label.stageHaarBond`: the bonds of `𝖻(D_j)` with an
  end in `Ω_j`, `h ≤ j < n`; `Label.IsSmallOld.stageHaarComponentBond`: they are Haar distributed
  bonds of the component.
* `CoreLean.WilsonLoop.Label.IsSmallOld.stageOldEquiv`: the variables of the level `h` as the data
  on these bonds.
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.HaarBlock.stageOldFieldsEquiv`: the old fields of
  `X` as the variables of the level `h` and the rest of a Haar block on these bonds.
* `CoreLean.WilsonLoop.Label.slabIndex`, `Label.IsSmallOld.stageSlabEquiv`: the variables of the
  level `n` as the field on the slab and the others.

## Main statements

* `Label.IsSmallOld.stageChainBonds_oldOrder`, `Label.stageChainStars_oldOrder`: the variables of
  the level `h`.
* `Label.stageChainBonds_self_succ`, `Label.stageChainStars_self`: the variables of the level `n`.
* `HaarBlock.measurePreserving_stageOldFieldsEquiv`, `HaarBlock.stageOldFieldsEquiv_fst_apply`: the
  identification of the old fields preserves the measures, and the variables of the level `h` are
  the data of the label.
* `Label.IsSmallOld.measurePreserving_stageSlabEquiv`.
* `MinimiserConstants.IsStageNumbers.isChangeOfVariables_stageChain_slab`: the composite of the
  stages from the field on the slab and the other variables of the level `n` to the data of the
  stages.

## References

* Core, `def:successive-sequences`, `def:preparatory-tests`, `lem:stage-coordinates`,
  `thm:r-operation`(v), `def:component-measure`.
-/

@[expose] public section

open Finset MeasureTheory Function

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx)

/-! ### The level `h`: the data of the stages -/

/-- **The Haar distributed data of the stages** (Core, `def:successive-sequences`(ii),
`lem:stage-coordinates`(iii)): the bonds of `𝖻(D_j)` with an end in `Ω_j`, for the stages
`h ≤ j < n`.  On them the field of the stage `j` is the datum `V_j` of the label. -/
abbrev stageHaarIndex : Type :=
  Σ j : Ico (P.oldOrder n) n, ↥(ℓ.stageFineBonds P X j (mem_Ico.1 j.2).2 ∩
    C.bondsMeeting j ((mem_Ico.1 j.2).2.trans_le ℓ.ord_le).le (ℓ.Ω j))

/-- The bond of the data of the label of an index of `stageHaarIndex`. -/
def stageHaarBond (k : ℓ.stageHaarIndex P X) : C.toScales.Bond :=
  ⟨k.1, k.2⟩

variable {ℓ P X}

@[simp]
theorem stageHaarBond_mk (j : Ico (P.oldOrder n) n)
    (b : ↥(ℓ.stageFineBonds P X j (mem_Ico.1 j.2).2 ∩
      C.bondsMeeting j ((mem_Ico.1 j.2).2.trans_le ℓ.ord_le).le (ℓ.Ω j))) :
    ℓ.stageHaarBond P X ⟨j, b⟩ = ⟨j, b⟩ :=
  rfl

/-- Distinct indices of `stageHaarIndex` are distinct bonds. -/
theorem stageHaarBond_injective : Injective (ℓ.stageHaarBond P X) := by
  rintro ⟨⟨j, hj⟩, b, hb⟩ ⟨⟨j', hj'⟩, b', hb'⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  cases eq_of_heq h
  rfl

/-- **The data of the stages as Haar distributed bonds of the component** (Core,
`lem:stage-coordinates`(iii); `IsSmallOld.mem_componentHaarBonds_of_mem_stageFineBonds`), for a
small and old component of a label whose relic regions are isolated: a block of the component on
its Haar distributed bonds gives one on the data of the stages (`HaarBlock.comap`). -/
def IsSmallOld.stageHaarComponentBond (hX : ℓ.IsSmallOld P X) (hℓ : ℓ.IsolatedRelics)
    (k : ℓ.stageHaarIndex P X) : ℓ.componentHaarBonds X :=
  ⟨ℓ.stageHaarBond P X k, hX.mem_componentHaarBonds_of_mem_stageFineBonds hℓ
    (mem_Ico.1 k.1.2).2 (mem_inter.1 k.2.2).1 (mem_inter.1 k.2.2).2⟩

@[simp]
theorem IsSmallOld.coe_stageHaarComponentBond (hX : ℓ.IsSmallOld P X) (hℓ : ℓ.IsolatedRelics)
    (k : ℓ.stageHaarIndex P X) :
    (hX.stageHaarComponentBond hℓ k : C.toScales.Bond) = ℓ.stageHaarBond P X k :=
  rfl

/-- Distinct data of the stages are distinct Haar distributed bonds of the component. -/
theorem IsSmallOld.stageHaarComponentBond_injective (hX : ℓ.IsSmallOld P X)
    (hℓ : ℓ.IsolatedRelics) : Injective (hX.stageHaarComponentBond hℓ) :=
  fun _ _ h ↦ stageHaarBond_injective (Subtype.mk.inj h)

/-- At the level `h` there are no coordinates: they are taken by the stages `j ≥ h`. -/
@[simp]
theorem stageChainStars_oldOrder (i : ℕ) : ℓ.stageChainStars P X (P.oldOrder n) i = ∅ :=
  dite_eq_right fun h ↦ absurd h.2.1 h.1.not_gt

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P X)
include hX

/-- **A bond of `𝖻(D_{j+1})` which is not a bond of `𝖼(D_j)` has an end in `Ω_{j+1}`**
(`stageCoarseBonds_inter_stageFineBonds_succ`). -/
theorem stageFineBonds_succ_sdiff_stageCoarseBonds {j : ℕ} (hj : j + 1 < n) :
    ℓ.stageFineBonds P X (j + 1) hj \ ℓ.stageCoarseBonds P X j (Nat.lt_of_succ_lt hj) =
      ℓ.stageFineBonds P X (j + 1) hj ∩
        C.bondsMeeting (j + 1) (hj.trans_le ℓ.ord_le).le (ℓ.Ω (j + 1)) := by
  rw [← sdiff_inter_self_right, hX.stageCoarseBonds_inter_stageFineBonds_succ hj,
    sdiff_sdiff_right_self]

/-- `stageFineBonds_oldOrder_subset_bondsMeeting_Ω` at an index equal to `h`. -/
theorem stageFineBonds_subset_bondsMeeting_Ω_of_eq {j : ℕ} (hj : P.oldOrder n = j) (hjn : j < n) :
    ℓ.stageFineBonds P X j hjn ⊆ C.bondsMeeting j (hjn.trans_le ℓ.ord_le).le (ℓ.Ω j) := by
  subst hj
  exact hX.stageFineBonds_oldOrder_subset_bondsMeeting_Ω

/-- **The fields of the level `h`** (Core, `def:successive-sequences`(ii)): the bonds of `𝖻(D_j)`
with an end in `Ω_j`, for `h ≤ j < n`.  At the scale `h` all of `𝖻(D_h)`, whose bonds have an end
in `Ω_h` (`stageFineBonds_oldOrder_subset_bondsMeeting_Ω`); at the scales `h < j < n` the bonds of
`𝖻(D_j)` outside `𝖼(D_{j-1})` (`stageFineBonds_succ_sdiff_stageCoarseBonds`). -/
theorem stageChainBonds_oldOrder (i : ℕ) :
    ℓ.stageChainBonds P X (P.oldOrder n) i =
      if h : P.oldOrder n ≤ i ∧ i < n then
        ℓ.stageFineBonds P X i h.2 ∩ C.bondsMeeting i (h.2.trans_le ℓ.ord_le).le (ℓ.Ω i)
      else ∅ := by
  cases i with
  | zero =>
    rw [stageChainBonds]
    by_cases h : P.oldOrder n = 0 ∧ 0 < n
    · rw [dite_eq_left h, dite_eq_left ⟨h.1.le, h.2⟩,
        inter_eq_left.2 (hX.stageFineBonds_subset_bondsMeeting_Ω_of_eq h.1 h.2)]
    · rw [dite_eq_right h, dite_eq_right fun h' ↦ h ⟨Nat.le_zero.1 h'.1, h'.2⟩]
  | succ k =>
    rw [stageChainBonds,
      dite_eq_right (show ¬(P.oldOrder n ≤ k ∧ k + 1 ≤ P.oldOrder n ∧ k < n) by omega), union_empty]
    by_cases h : P.oldOrder n ≤ k + 1 ∧ k + 1 < n
    · rw [dite_eq_left h, dite_eq_left h]
      split_ifs with hk
      · exact (inter_eq_left.2 (hX.stageFineBonds_subset_bondsMeeting_Ω_of_eq hk.symm h.2)).symm
      · exact hX.stageFineBonds_succ_sdiff_stageCoarseBonds h.2
    · rw [dite_eq_right h, dite_eq_right h]

/-- **A field of the level `h`** is a bond of `𝖻(D_i)` with an end in `Ω_i`, `h ≤ i < n`
(`stageChainBonds_oldOrder`). -/
theorem inl_mk_mem_stageChainIndex_oldOrder {i : ℕ} {b : Fin 4 × Site (C.cellNum i)} :
    .inl ⟨i, b⟩ ∈ ℓ.stageChainIndex P X (P.oldOrder n) ↔
      ∃ h : P.oldOrder n ≤ i ∧ i < n, b ∈ ℓ.stageFineBonds P X i h.2 ∩
        C.bondsMeeting i (h.2.trans_le ℓ.ord_le).le (ℓ.Ω i) := by
  rw [inl_mk_mem_stageChainIndex, hX.stageChainBonds_oldOrder]
  split_ifs with h
  · exact ⟨fun hb ↦ ⟨h, hb⟩, fun ⟨_, hb⟩ ↦ hb⟩
  · exact ⟨fun hb ↦ absurd hb (notMem_empty _), fun ⟨h', _⟩ ↦ absurd h' h⟩

/-- **The variables of the level `h` are the data of the stages**: the bonds of `stageHaarIndex`,
as fields (`Sum.inl`). -/
def stageHaarIndexEquiv : ℓ.stageHaarIndex P X ≃ ℓ.stageChainIndex P X (P.oldOrder n) :=
  .ofBijective (fun k ↦ ⟨.inl (ℓ.stageHaarBond P X k), hX.inl_mk_mem_stageChainIndex_oldOrder.2
      ⟨⟨(mem_Ico.1 k.1.2).1, (mem_Ico.1 k.1.2).2⟩, k.2.2⟩⟩) <| by
    refine ⟨fun k k' h ↦ stageHaarBond_injective (Sum.inl_injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨⟨i, b⟩ | ⟨i, b⟩, hb⟩
    · obtain ⟨h, hb⟩ := hX.inl_mk_mem_stageChainIndex_oldOrder.1 hb
      exact ⟨⟨⟨i, mem_Ico.2 h⟩, b, hb⟩, rfl⟩
    · rw [inr_mk_mem_stageChainIndex, stageChainStars_oldOrder] at hb
      exact absurd hb (notMem_empty _)

@[simp]
theorem stageHaarIndexEquiv_apply_coe (k : ℓ.stageHaarIndex P X) :
    (hX.stageHaarIndexEquiv k : C.toScales.Bond ⊕ C.toScales.Bond) = .inl (ℓ.stageHaarBond P X k) :=
  rfl

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The variables of the level `h` as the data of the stages**, on the bonds of
`stageHaarIndex`. -/
def stageOldEquiv : ℓ.stageChainSpace P X hG (P.oldOrder n) ≃ᵐ (ℓ.stageHaarIndex P X → G.carrier) :=
  (MeasurableEquiv.piCongrLeft (fun i : ℓ.stageChainIndex P X (P.oldOrder n) ↦
    FieldOrCoord G hG C.toScales.Bond i.1) hX.stageHaarIndexEquiv).symm

@[simp]
theorem stageOldEquiv_apply (y : ℓ.stageChainSpace P X hG (P.oldOrder n))
    (k : ℓ.stageHaarIndex P X) : hX.stageOldEquiv hG y k = y (hX.stageHaarIndexEquiv k) :=
  rfl

/-- **The variables of the level `h` at the data of the stages**: the inverse of `stageOldEquiv`
puts the datum of the bond `stageHaarBond k` on the variable `k`. -/
theorem stageOldEquiv_symm_apply (z : ℓ.stageHaarIndex P X → G.carrier)
    (k : ℓ.stageHaarIndex P X) : (hX.stageOldEquiv hG).symm z (hX.stageHaarIndexEquiv k) = z k :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun i : ℓ.stageChainIndex P X (P.oldOrder n) ↦
    FieldOrCoord G hG C.toScales.Bond i.1) hX.stageHaarIndexEquiv z k

/-- **The identification of the variables of the level `h` with the data of the stages preserves
the measures**: the product of the Haar measures. -/
theorem measurePreserving_stageOldEquiv [CompactSpace G.carrier] :
    MeasurePreserving (hX.stageOldEquiv hG) (ℓ.stageChainMeasure P X hG (P.oldOrder n))
      (Measure.pi fun _ ↦ haar G) :=
  (measurePreserving_piCongrLeft (fun i : ℓ.stageChainIndex P X (P.oldOrder n) ↦
    fieldOrCoordMeasure G hG C.toScales.Bond i.1) hX.stageHaarIndexEquiv).symm _

end IsSmallOld

/-! ### The level `n`: the variables of the integral -/

/-- **The coordinates of the level `n`** are those of all the stages `h ≤ i < n`. -/
theorem stageChainStars_self (i : ℕ) :
    ℓ.stageChainStars P X n i =
      if h : P.oldOrder n ≤ i ∧ i < n then ℓ.stageStarBonds P X i h.2 else ∅ := by
  unfold stageChainStars
  by_cases h : P.oldOrder n ≤ i ∧ i < n
  · rw [dite_eq_left ⟨h.1, h.2, h.2⟩, dite_eq_left h]
  · rw [dite_eq_right fun h' ↦ h ⟨h'.1, h'.2.2⟩, dite_eq_right h]

/-- **The fields of the level `n` of the scale `0`**: none, since no stage writes a field there. -/
@[simp]
theorem stageChainBonds_self_zero : ℓ.stageChainBonds P X n 0 = ∅ :=
  dite_eq_right fun h ↦ absurd (h.1 ▸ h.2) (lt_irrefl 0)

/-- **The fields of the level `n` of the scale `k + 1`** are the averages of the stage `k` which no
stage writes (`stageFreeCoarseBonds`), for `h ≤ k < n`. -/
theorem stageChainBonds_self_succ (k : ℕ) :
    ℓ.stageChainBonds P X n (k + 1) =
      if h : P.oldOrder n ≤ k ∧ k < n then ℓ.stageFreeCoarseBonds P X k h.2 else ∅ := by
  rw [stageChainBonds, dite_eq_right (show ¬(n ≤ k + 1 ∧ k + 1 < n) by omega),
    empty_union]
  by_cases h : P.oldOrder n ≤ k ∧ k < n
  · rw [dite_eq_left ⟨h.1, h.2, h.2⟩, dite_eq_left h]
  · rw [dite_eq_right fun h' ↦ h ⟨h'.1, h'.2.2⟩, dite_eq_right h]

/-- The last stage writes no field of its averages: all of `𝖼(D_{n-1})` is free. -/
theorem stageFreeCoarseBonds_last {j : ℕ} {ℓ : Label C (j + 1)} {P : OperationParams}
    {X : Finset (C.pi (j + 1) ℓ.ord_le).Idx} :
    ℓ.stageFreeCoarseBonds P X j j.lt_succ_self = ℓ.stageCoarseBonds P X j j.lt_succ_self :=
  dite_eq_right (lt_irrefl _)

section Slab

variable {j : ℕ} (ℓ : Label C (j + 1)) (P : ROperationParams)
  (X : Finset (C.pi (j + 1) ℓ.ord_le).Idx)

/-- **The variables of the field on the slab** of `X` (`Label.slabBonds`), as fields of the scale
`n = j + 1` (`Sum.inl`). -/
def slabIndex : Finset (C.toScales.Bond ⊕ C.toScales.Bond) :=
  ((ℓ.slabBonds P X).map (C.bondMk (j + 1))).map Embedding.inl

variable {ℓ P X}

/-- **The field on the slab is a variable of the level `n`** (Core, `def:preparatory-tests`,
`lem:preparatory-geometry`(iii)): the slab lies in `𝖼(D_{n-1})`
(`slabBonds_subset_stageCoarseBonds`), all of whose averages are variables of the level `n`.  The
level is written
`h + (n - h)`, as the composite of the stages (`IsSmallOld.stageChain`) reads it. -/
theorem IsSmallOld.slabIndex_subset_stageChainIndex (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hℓ : ℓ.IsolatedRelics) :
    ℓ.slabIndex P X ⊆ ℓ.stageChainIndex P.toOperationParams X
      (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) := by
  rw [Nat.add_sub_cancel' hX.oldOrder_lt.le]
  intro i hi
  obtain ⟨b, hb, rfl⟩ := mem_map.1 hi
  obtain ⟨c, hc, rfl⟩ := mem_map.1 hb
  rw [Embedding.inl_apply, Scales.bondMk_apply, inl_mk_mem_stageChainIndex,
    stageChainBonds_self_succ, dite_eq_left ⟨Nat.le_of_lt_succ hX.oldOrder_lt, j.lt_succ_self⟩,
    stageFreeCoarseBonds_last]
  exact hX.slabBonds_subset_stageCoarseBonds hℓ hc

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The variables of the level `n` as the field on the slab and the others** (Core,
`thm:r-operation`(v)): the field on the slab, on which the integral of the component fixes the
field `V_n`, and the averages of `𝖼(D_j)` off the slab and the coordinates `B_j`, which are
variables of the integral. -/
def IsSmallOld.stageSlabEquiv (hX : ℓ.IsSmallOld P.toOperationParams X) (hℓ : ℓ.IsolatedRelics) :
    ℓ.stageChainSpace P.toOperationParams X hG
        (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) ≃ᵐ
      (ℓ.slabBonds P X → G.carrier) ×
        ((i : ↥(ℓ.stageChainIndex P.toOperationParams X
            (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) \ ℓ.slabIndex P X)) →
          FieldOrCoord G hG C.toScales.Bond i.1) :=
  (MeasurableEquiv.piFinsetUnionSplit
    (union_sdiff_of_subset (hX.slabIndex_subset_stageChainIndex hℓ)).symm disjoint_sdiff).trans
    (MeasurableEquiv.prodCongr ((MeasurableEquiv.piFinsetMap _ Embedding.inl _).trans
      (MeasurableEquiv.piFinsetMap (fun b ↦ FieldOrCoord G hG C.toScales.Bond (.inl b))
        (C.bondMk (j + 1)) _)) (.refl _))

/-- **The splitting of the variables of the level `n` preserves the measures**: the product of the
Haar measure on the slab and of the measures of the other variables. -/
theorem IsSmallOld.measurePreserving_stageSlabEquiv [CompactSpace G.carrier]
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hℓ : ℓ.IsolatedRelics) :
    MeasurePreserving (hX.stageSlabEquiv hG hℓ)
      (ℓ.stageChainMeasure P.toOperationParams X hG
        (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))))
      ((Measure.pi fun _ ↦ haar G).prod
        (Measure.pi fun i : ↥(ℓ.stageChainIndex P.toOperationParams X
            (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) \ ℓ.slabIndex P X) ↦
          fieldOrCoordMeasure G hG C.toScales.Bond i.1)) :=
  (measurePreserving_piFinsetUnionSplit _ _ _).trans <| MeasurableEquiv.measurePreserving_prodCongr
    ((measurePreserving_piFinsetMap _).trans (measurePreserving_piFinsetMap fun _ ↦ haar G))
    (MeasurePreserving.id _)

end Slab

end Label

/-! ### The old fields of a component -/

namespace DensityTerm.ComponentForm.HaarBlock

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} {t : CoreTerm C G n}
  {f : t.ComponentForm} {X : t.label.largeComponents} {P : OperationParams}
  (B : f.HaarBlock X (t.label.stageHaarIndex P X) (t.label.stageHaarBond P X))
  (hX : t.label.IsSmallOld P X) (hG : G.LieInput)

/-- **The old fields of a small and old component as the variables of the level `h` and the rest**
(Core, `def:component-measure`, `lem:stage-coordinates`(iii)): a Haar block on the data of the
stages (`stageHaarIndex`) splits the fields of `X` into these data, which are the variables of the
chain at the level `h` (`IsSmallOld.stageOldEquiv`), and the rest of the block. -/
def stageOldFieldsEquiv : f.Φ X ≃ᵐ t.label.stageChainSpace P X hG (P.oldOrder n) × B.factor.Rest :=
  B.factor.equiv.trans (MeasurableEquiv.prodCongr (hX.stageOldEquiv hG).symm (.refl _))

/-- **The splitting of the old fields preserves the measures**: `τ_X` becomes the product of the
measure of the variables of the level `h` and of the measure of the rest. -/
theorem measurePreserving_stageOldFieldsEquiv :
    MeasurePreserving (B.stageOldFieldsEquiv hX hG) (f.τ X)
      ((t.label.stageChainMeasure P X hG (P.oldOrder n)).prod B.factor.restMeasure) :=
  B.factor.measurePreserving_equiv.trans <| MeasurableEquiv.measurePreserving_prodCongr
    ((hX.measurePreserving_stageOldEquiv hG).symm _) (MeasurePreserving.id _)

/-- **The variables of the level `h` are the data of the label** (Core,
`def:successive-sequences`(ii)): at a field `x` of the term, the variable of the bond
`stageHaarBond k` among the old fields of `X` is the datum of the label there. -/
theorem stageOldFieldsEquiv_fst_apply (x : t.Field) (k : t.label.stageHaarIndex P X) :
    (B.stageOldFieldsEquiv hX hG ((f.split x).2 X)).1 (hX.stageHaarIndexEquiv k) =
      (t.data x).toBond (t.label.stageHaarBond P X k) := by
  rw [B.data_eq]
  exact (hX.stageOldEquiv_symm_apply hG _ k)

end DensityTerm.ComponentForm.HaarBlock

/-! ### The composite of the stages in these coordinates -/

namespace MinimiserConstants

open Label Label.IsSmallOld Measure

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ}
  {C : CubeSystem} {𝔫 : StageNumbers C G} {j : ℕ} {ℓ : Label C (j + 1)} {P : ROperationParams}
  {X : Finset (C.pi (j + 1) ℓ.ord_le).Idx}

/-- **The composite of the stages from the field on the slab and the other variables of the
integral to the data of the stages** (Core, `thm:r-operation`(v), `lem:stage-coordinates`(iii)):
`isChangeOfVariables_stageChain`, with the variables of the level `n` split into the field on the
slab and the others (`stageSlabEquiv`), and those of the level `h` read as the data of the label on
the bonds of `𝖻(D_j)` with an end in `Ω_j` (`stageOldEquiv`).  It carries the product of the Haar
measure on the slab and of the measures of the other variables, on the domain of the chain
(`stageChainDomain`) and with the product of the densities of the stages (`stageChainWeight`),
to the product Haar measure of the data of the stages on the image.  As in
`isChangeOfVariables_stageChain`, the stages read the fixed fields from `V₀` overwritten by the
variables which they keep. -/
theorem IsStageNumbers.isChangeOfVariables_stageChain_slab
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P (j + 1)) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hℓ : ℓ.IsolatedRelics)
    (V₀ : Data G C.toScales) :
    IsChangeOfVariables (hX.stageOldEquiv 𝔫.cubeTest.hG ∘ hX.stageChain hL 𝔫 V₀ 0 ∘
        (hX.stageSlabEquiv 𝔫.cubeTest.hG hℓ).symm)
      (((Measure.pi fun _ ↦ haar G).prod
        (Measure.pi fun i : ↥(ℓ.stageChainIndex P.toOperationParams X
            (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) \ ℓ.slabIndex P X) ↦
          fieldOrCoordMeasure G 𝔫.cubeTest.hG C.toScales.Bond i.1)).restrict
        ((hX.stageSlabEquiv 𝔫.cubeTest.hG hℓ).symm ⁻¹' hX.stageChainDomain hL 𝔫 V₀))
      (hX.stageChainWeight hL 𝔫 V₀ ∘ (hX.stageSlabEquiv 𝔫.cubeTest.hG hℓ).symm)
      ((Measure.pi fun _ ↦ haar G).restrict (hX.stageOldEquiv 𝔫.cubeTest.hG ''
        (hX.stageChain hL 𝔫 V₀ 0 '' hX.stageChainDomain hL 𝔫 V₀))) :=
  (hN.isChangeOfVariables_stageChain hc hX hL V₀).transport
    (hX.stageSlabEquiv 𝔫.cubeTest.hG hℓ).symm.measurableEmbedding
    ((hX.measurePreserving_stageSlabEquiv 𝔫.cubeTest.hG hℓ).symm _)
    (hX.stageOldEquiv 𝔫.cubeTest.hG).measurableEmbedding
    (hX.measurePreserving_stageOldEquiv 𝔫.cubeTest.hG)

end MinimiserConstants

end WilsonLoop

end CoreLean
