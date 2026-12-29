module

public import CoreLean.WilsonLoop.Core.LocalHaarBlocks
public import CoreLean.WilsonLoop.Core.StageReadBonds

/-!
# The bonds which a stage reads are layer bonds or written by an earlier stage

The stage `j = h + m` of the operation on a small and old component `X` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:stage-coordinates`) reads the data `V^{(m)}` on the
bonds `stageReadBonds m` (`Core/StageReadBonds.lean`).  The chain of the stages starts from data
`V₀` and each stage `i` writes its averages on `𝖼(D_i)` (`stageNewData`).  So the stage `j` reads
`V₀` on the bonds of `stageReadBonds m` which no earlier stage writes.  This file shows that these
are bonds of the layers of the label which meet `X` (`Label.componentLayerBonds`), the set on which
the blocks of the run are in local form (`Core/LocalHaarBlocks.lean`):

* a bond of the layer `i` of the `m`-th sequence `Ω^{(m)}` which meets `X` has an end in `Ω_i` and
  is a bond of the layer `i` of the label, or has an end in `Ω''_i \ Ω_i = D_{i-1} ∪ …` and none in
  `Ω_i`, so it is a bond of `𝖼(D_{i-1})`, written by the stage `i - 1 < h + m`
  (`mem_componentLayerBonds_or_mem_stageAverageBonds`);
* the bonds of `𝖿'(D_j)` lie in the layer `j` of the `(m+1)`-th sequence (the proof of
  `lem:stage-coordinates`(i)) and within `X`;
* the bonds of `T^{(n)}` within `X ∩ Ω_n` are bonds of the layer `n` of the label.

## Main statements

* `Label.IsSmallOld.mem_componentLayerBonds_or_mem_stageAverageBonds`: the layers of the `m`-th
  sequence which meet `X`.
* `Label.IsSmallOld.stageFixedBonds_subset_dataBonds`: `𝖿'(D_j) ⊆ 𝖣_X`; so
  `Label.IsSmallOld.stageReadBonds_subset_dataBonds`.
* `Label.IsSmallOld.stageReadBonds_subset`: the bonds which the stage `h + m` reads are bonds of the
  layers of the label which meet `X`, or bonds of `𝖼(D_i)` for an earlier stage `i`.

## References

* Core, `def:successive-sequences`, `def:preparatory-tests`, `lem:reduced-regions`,
  `lem:stage-coordinates`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)

include hX in
/-- The domains of the label lie in those of the `m`-th sequence: `Ω_i ⊆ Ω''_i`. -/
theorem Ω_subset_stageΩ (m i : ℕ) : ℓ.Ω i ⊆ ℓ.stageΩ P X m i := by
  unfold stageΩ
  split_ifs
  exacts [hX.Ω_subset_reducedΩ i, Subset.rfl]

/-- **A bond of a layer of the `m`-th sequence which meets `X` is a bond of the layer of the label
or one of `𝖼(D_j)` for a stage `j < h + m`** (Core, `def:successive-sequences`,
`eq:reduced-domains`): it has no end in `Ω_{i+1} ⊆ Ω^{(m)}_{i+1}`.  If it has an end in `Ω_i` it is
a bond of the layer `i` of the label.  Otherwise its end in `Ω^{(m)}_i` is not in `Ω_i`, so
`h < i ≤ h + m`, and it lies in `Ω''_i \ Ω_i ⊆ D_{i-1}` (`reducedΩ_eq_union_stageDomain`). -/
theorem mem_componentLayerBonds_or_mem_stageAverageBonds {m i : ℕ} (hin : i ≤ n)
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageSeq hL m).layerBonds i (hin.trans ℓ.ord_le))
    (hbX : b ∈ C.bondsMeeting i (hin.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites X)) :
    ⟨i, b⟩ ∈ ℓ.componentLayerBonds X ∨ ∃ j, ∃ hj : j < n, P.oldOrder n ≤ j ∧
      j < P.oldOrder n + m ∧ ⟨i, b⟩ ∈ ℓ.stageAverageBonds P X j hj := by
  rw [DomainSeq.layerBonds_eq_sdiff, mem_sdiff, stageSeq_Ω] at hb
  obtain ⟨hb₁, hb₂⟩ := hb
  have hΩ' : b ∉ C.bondsMeeting i (hin.trans ℓ.ord_le) (ℓ.Ω (i + 1)) :=
    fun h ↦ hb₂ (Scales.bondsMeeting_mono (hX.Ω_subset_stageΩ m (i + 1)) h)
  by_cases hΩ : b ∈ C.bondsMeeting i (hin.trans ℓ.ord_le) (ℓ.Ω i)
  · refine .inl ((mk_mem_componentLayerBonds hin).2 ⟨?_, hbX⟩)
    rw [DomainSeq.layerBonds_eq_sdiff]
    exact mem_sdiff.2 ⟨hΩ, hΩ'⟩
  have hi : P.oldOrder n < i ∧ i ≤ P.oldOrder n + m := by
    refine ⟨lt_of_not_ge fun h ↦ hΩ ?_, le_of_not_gt fun h ↦ hΩ ?_⟩
    · rwa [stageΩ_of_le (by omega), reducedΩ_of_le_oldOrder h] at hb₁
    · rwa [stageΩ_of_gt h] at hb₁
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [stageΩ_of_le hi.2, hX.reducedΩ_eq_union_stageDomain, Scales.bondsMeeting_union,
    mem_union] at hb₁
  exact .inr ⟨j, by omega, by omega, by omega,
    mk_mem_stageAverageBonds.2 (mem_stageCoarseBonds.2 ⟨hb₁.resolve_left hΩ, hΩ⟩)⟩

include hX in
/-- **The bonds `𝖿'(D_j)` of the fixed field lie within `X`**: they lie in the blocks of the bonds
of `𝖼(D_j)`, which lie within `X`, a union of cells of the scale `j + 1`. -/
theorem stageFixedBonds_subset_bondsWithin {j : ℕ} (hj : j < n) {b : Fin 4 × Site (C.cellNum j)}
    (hb : ⟨j, b⟩ ∈ ℓ.stageFixedBonds P X j hj) :
    b ∈ C.bondsWithin j (hj.trans_le ℓ.ord_le).le ((C.pi n ℓ.ord_le).unionSites X) := by
  obtain ⟨b', ⟨b, ⟨-, c, hc, hb₁, hb₂⟩, rfl⟩, hb'⟩ := hb
  obtain rfl := (Sigma.mk.inj hb').2.eq
  exact Scales.unitBond_symm_mem_bondsWithin_of_blockPair
    ((CubeGrid.isUnion_unionSites X).of_dvd (Scales.grid_side_dvd _ _ (by omega)))
    (hX.stageCoarseBonds_subset_bondsWithin j hj hc) hb₁ hb₂

include hX in
/-- **`𝖿'(D_j) ⊆ 𝖣_X`**: the bonds of the fixed field lie within `X`
(`stageFixedBonds_subset_bondsWithin`) and have no end in `Ω_{j+1}`
(`notMem_bondsMeeting_of_mem_fixedBonds`). -/
theorem stageFixedBonds_subset_dataBonds {j : ℕ} (hj : j < n) :
    ℓ.stageFixedBonds P X j hj ⊆ ℓ.dataBonds X := by
  rintro ⟨i, b⟩ hb
  obtain rfl : i = j := fst_eq_of_mem_stageFixedBonds hb
  refine mk_mem_dataBonds hj.le (hX.stageFixedBonds_subset_bondsWithin hj hb) fun h ↦ ?_
  obtain ⟨b', ⟨b'', hb'', rfl⟩, hb'⟩ := hb
  obtain rfl := (Sigma.mk.inj hb').2.eq
  exact hX.notMem_bondsMeeting_of_mem_fixedBonds hb''
    (Scales.bondsMeeting_mono subset_union_left h)

/-- **The bonds which the stage `h + m` reads lie in `𝖣_X`**
(`stageLocalReadBonds_subset_dataBonds`, `stageFixedBonds_subset_dataBonds`). -/
theorem stageReadBonds_subset_dataBonds {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (m : ℕ) (hm : P.oldOrder n + m < n) :
    hX.stageReadBonds hL m hm ⊆ ℓ.dataBonds X :=
  Set.union_subset (Set.sdiff_subset.trans (hX.stageLocalReadBonds_subset_dataBonds hL _))
    (hX.stageFixedBonds_subset_dataBonds hm)

/-- **The bonds which the stage `h + m` reads are bonds of the layers of the label which meet `X`,
or bonds of `𝖼(D_i)` which an earlier stage `h ≤ i < h + m` writes** (Core,
`lem:stage-coordinates`, `def:successive-sequences`(ii)): so the stage reads the data `V₀` from
which the chain starts on bonds of `componentLayerBonds X` only.

* A bond of a layer `i` of the `(m+1)`-th sequence within `X` is one of the layer `i` of the label
  which meets `X`, or one of `𝖼(D_{i-1})` with `i - 1 ≤ h + m`
  (`mem_componentLayerBonds_or_mem_stageAverageBonds`); the stage does not read `𝖼(D_{h+m})`.
* A bond of `T^{(n)}` within `X ∩ Ω_n` is one of the layer `n` of the label.
* A bond of `𝖿'(D_{h+m})` is one of the layer `h + m` of the `(m+1)`-th sequence (the proof of
  `lem:stage-coordinates`(i), `DomainSeq.mem_layerBonds_of_mem_fixedBonds`) within `X`
  (`stageFixedBonds_subset_bondsWithin`). -/
theorem stageReadBonds_subset {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (m : ℕ) (hm : P.oldOrder n + m < n) :
    hX.stageReadBonds hL m hm ⊆ ℓ.componentLayerBonds X ∪
      ⋃ (i) (hi : i < n) (_ : P.oldOrder n ≤ i) (_ : i < P.oldOrder n + m),
        ℓ.stageAverageBonds P.toOperationParams X i hi := by
  -- the bonds of the layers of the `(m+1)`-th sequence within `X`
  have hlayer {i : ℕ} (hin : i ≤ n) {b : Fin 4 × Site (C.cellNum i)}
      (hb : b ∈ (hX.stageSeq hL (m + 1)).layerBonds i (hin.trans ℓ.ord_le))
      (hbX : b ∈ C.bondsWithin i (hin.trans ℓ.ord_le) ((C.pi n ℓ.ord_le).unionSites X))
      (hba : ⟨i, b⟩ ∉ ℓ.stageAverageBonds P.toOperationParams X (P.oldOrder n + m) hm) :
      ⟨i, b⟩ ∈ ℓ.componentLayerBonds X ∪
        ⋃ (i) (hi : i < n) (_ : P.oldOrder n ≤ i) (_ : i < P.oldOrder n + m),
          ℓ.stageAverageBonds P.toOperationParams X i hi := by
    rcases hX.mem_componentLayerBonds_or_mem_stageAverageBonds hL hin hb
      (Scales.bondsWithin_subset_bondsMeeting _ hbX) with h | ⟨j, hj, hhj, hjm, hja⟩
    · exact .inl h
    have hjm' : j < P.oldOrder n + m :=
      lt_of_le_of_ne (by omega) fun h ↦ hba (by subst h; exact hja)
    simp only [Set.mem_union, Set.mem_iUnion]
    exact .inr ⟨j, hj, hhj, hjm', hja⟩
  rintro ⟨i, b⟩ (⟨⟨⟨hik, hl⟩, hbX⟩ | ⟨hbX, hin⟩, hba⟩ | hfix)
  · obtain ⟨_, hin, hbW⟩ := Scales.mem_bondsUpTo_iff_mem_bondsWithin.1 hbX
    exact hlayer hin hl hbW hba
  · obtain ⟨_, hin', hbW⟩ := Scales.mem_bondsUpTo_iff_mem_bondsWithin.1 hbX
    obtain rfl : i = n := le_antisymm hin' hin
    refine .inl ((mk_mem_componentLayerBonds le_rfl).2 ⟨?_, Scales.bondsWithin_subset_bondsMeeting _
      (Scales.bondsWithin_mono inter_subset_left hbW)⟩)
    rw [layerBonds_self]
    exact Scales.bondsWithin_subset_bondsMeeting _ (Scales.bondsWithin_mono inter_subset_right hbW)
  · obtain rfl : i = P.oldOrder n + m := fst_eq_of_mem_stageFixedBonds hfix
    have hbW := hX.stageFixedBonds_subset_bondsWithin hm hfix
    obtain ⟨b', ⟨b'', hb'', rfl⟩, hb'⟩ := hfix
    obtain rfl := (Sigma.mk.inj hb').2.eq
    refine hlayer hm.le ?_ hbW fun h ↦ ?_
    · exact (hX.stageSeq hL (m + 1)).mem_layerBonds_of_mem_fixedBonds (hm.trans_le ℓ.ord_le)
        C.two_mul_L_le_mul_pow_eM ((hX.isPartOfStep_stageSeq hL hm).fixedBonds_subset hb'')
    · have h' : P.oldOrder n + m = P.oldOrder n + m + 1 := fst_eq_of_mem_stageAverageBonds h
      omega

end Label.IsSmallOld

end WilsonLoop

end CoreLean
