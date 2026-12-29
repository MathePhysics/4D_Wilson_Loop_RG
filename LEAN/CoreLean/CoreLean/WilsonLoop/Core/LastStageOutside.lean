module

public import CoreLean.WilsonLoop.Core.ChainLabelField
public import CoreLean.WilsonLoop.Core.LabelDataRealExists
public import CoreLean.WilsonLoop.Core.StageBoundaryRegion

/-!
# The last stage of the label near the complement of a component

The data `𝖵^{(N)}_X` of the last stage and the localised sequence `𝒮^X_N` of a small and old
component `X` differ from the straight extension of the averages and from the minimal sequence of
`X` in the box `Λ_X` and near the old region `W_h` only.  Both lie deep in `X`: with the operation
`∼` of `𝗋_n`, `Λ_X` and `W_h^{∼1}` lie in `X^{∼-6}`.  So in `X ∖ X^{∼-k}`, `k ≤ 6`, the
configuration `c^{(N)}_X` and the minimal configuration `U^r_0` of the box have the same data and
the same domains.  The Core uses this near the complement of `X` for `lem:component-hypotheses`(ii)
and for `prop:lumped-real`, "The local part", (5).

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.sdiff_componentInterior_subset_reducedΩ`:
  `X ∖ X^{∼-k} ⊆ Ω''_i`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.minimalDomain_sdiff_subset_stageLocalSeq_Ω`: the domains of
  the minimal sequence outside `X^{∼-k}` lie in those of `𝒮^X_N`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.lastStageData_eq_cubeData`: the data at the bonds in `X`
  with no end in `X^{∼-k}`.

## References

* Core, `lem:reduced-regions`(ii), `def:label-data`(i), `def:successive-sequences`(iii),
  `lem:component-hypotheses`(ii), `prop:lumped-real` (the proof, "The local part", (5)).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.IsSmallOld

open Blocks SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {P : ROperationParams}
  (hX : ℓ.IsSmallOld P.toOperationParams X)

include hX

/-- **Outside `X^{∼-k}`, `k ≤ 7`, the reduced domains of the last stage are all of `X`** (Core,
`lem:reduced-regions`(ii)): `X ∖ X^{∼-k} ⊆ Ω''_i` for `i ≤ n`, since the reduced regions `Z''_i`
lie in `W_{i-1}^{∼3} ⊆ X^{∼-7}`. -/
theorem sdiff_componentInterior_subset_reducedΩ {k : ℕ} (hk : k ≤ 7) {i : ℕ} (hi : i ≤ n) :
    (C.pi n ℓ.ord_le).unionSites X \ ℓ.componentInterior X k ⊆
      ℓ.reducedΩ P.toOperationParams X i := fun x hx ↦ by
  obtain ⟨hxX, hxI⟩ := mem_sdiff.1 hx
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  rcases le_or_gt i (P.oldOrder n) with hih | hih
  · have hΩ : x ∈ ℓ.Ω (P.oldOrder n) := by_contra fun h ↦ hxI
      (hX.oldNbhd_subset_componentInterior le_rfl hX.oldOrder_lt (by omega)
        (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2 ⟨hxX, h⟩)))
    unfold reducedΩ
    rw [ite_eq_left hih]
    exact ℓ.toDomainSeq.Ω_anti hih hΩ
  · refine (mem_reducedΩ_iff_of_mem_unionSites hih hxX).2 fun h ↦ hxI ?_
    refine hX.oldNbhd_subset_componentInterior h1.le (by omega) (m := 3) (by omega) ?_
    rw [← hX.reducedRegion_self]
    exact hX.reducedRegion_mono hih.le hi h

/-- **Outside `X^{∼-k}`, `k ≤ 7`, the localised sequence of the last stage is the minimal sequence
of `X`** (Core, `def:successive-sequences`(iii), `prop:lumped-real`, "The local part", (5)): the
domains of the minimal sequence outside `X^{∼-k}` lie in those of `𝒮^X_N`.  The other inclusion
holds on all of `X` (`DomainSeq.localisedSeq_Ω_subset_minimalSeq`). -/
theorem minimalDomain_sdiff_subset_stageLocalSeq_Ω (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {k : ℕ}
    (hk : k ≤ 7) {i : ℕ} (hi : i ≤ n) :
    (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).Ω i \
      ℓ.componentInterior X k ⊆ (hX.stageLocalSeq hL 𝔫 P.depth).Ω i := fun x hx ↦ by
  obtain ⟨hxD, hxI⟩ := mem_sdiff.1 hx
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · simp [(hX.stageLocalSeq hL 𝔫 P.depth).Ω_zero]
  replace hxD : x ∈ minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
      ((C.pi n ℓ.ord_le).unionSites X) i := by
    rwa [CubeTestParams.freeSeq, minimalSeq_Ω_of_le hi] at hxD
  refine (hX.mem_stageLocalSeq_Ω hL 𝔫 hi).2 ⟨?_, hxD⟩
  rw [stageΩ_depth hX.depth_le]
  exact hX.sdiff_componentInterior_subset_reducedΩ hk hi
    (mem_sdiff.2 ⟨minimalDomain_subset hi₀ hxD, hxI⟩)

variable [CompactSpace G.carrier]

/-- **Outside `X^{∼-k}`, `k ≤ 6`, the data of the last stage are the straight extension of the
averages** (Core, `def:label-data`(i), `prop:lumped-real`, "The local part", (5)): let the data
`Z = 𝖵^{(N)}_X` be formed with the averages `Vn`, which are those of a gauge field `U` on the bonds
of the layer `n` in `X` with no end in the box `Λ_X`.  Then at the bonds of the layers of `𝒮^X_N` in
`X` with no end in `X^{∼-k}` the data are the averages of the straight extension of `U`.  The box
and `W_h^{∼1}`, where the data are others, lie in `X^{∼-6}`. -/
theorem lastStageData_eq_cubeData (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {k : ℕ} (hk : k ≤ 6)
    {Z : Data G C.toScales} {Vn : Config N (C.cellNum n)} {V₀ : ComplexData N C.toScales}
    {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} {F : ComplexData N C.toScales}
    (hZ : Z.toComplex = hX.lastStageData hL 𝔫 Vn V₀ B' F) {U : GField G (C.cellNum n)}
    (hU : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), Vn b.1 b.2 = U.toConfig b.1 b.2)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
    (hbX : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X))
    (hbI : b ∉ C.bondsMeeting i hi (ℓ.componentInterior X k)) :
    Z i b.1 b.2 = cubeData C 𝔫.cubeTest.hr n ℓ.ord_le U i b.1 b.2 := by
  have hin := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
  have hΛ := hX.treatedBox_subset_componentInterior (hk.trans (by norm_num))
  have hW := hX.oldNbhd_subset_componentInterior le_rfl hX.oldOrder_lt (m := 1) (k := k) (by omega)
  have hU' : ∀ c ∈ C.bondsWithin n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X \ ℓ.componentInterior X k),
      Vn c.1 c.2 = U.toConfig c.1 c.2 := fun c hc ↦ by
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hc
    exact hU c (Scales.mem_outerBonds.2 ⟨Scales.bondsWithin_mono sdiff_subset hc, fun h ↦
      (Scales.mem_bondsMeeting.1 h).elim (fun h ↦ (mem_sdiff.1 h₁).2 (hΛ h))
        fun h ↦ (mem_sdiff.1 h₂).2 (hΛ h)⟩)
  have hbY : b ∈ C.bondsWithin i hi
      ((C.pi n ℓ.ord_le).unionSites X \ ℓ.componentInterior X k) := by
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbX
    exact Scales.mem_bondsWithin.2
      ⟨mem_sdiff.2 ⟨h₁, fun h ↦ hbI (Scales.mem_bondsMeeting.2 (.inl h))⟩,
        mem_sdiff.2 ⟨h₂, fun h ↦ hbI (Scales.mem_bondsMeeting.2 (.inr h))⟩⟩
  refine Subtype.ext ((congrFun₂ (congrFun hZ i) b.1 b.2).trans ?_)
  rw [hX.lastStageData_apply_of_notMem hL 𝔫 (mem_inter.2 ⟨hb, hbX⟩)
      (fun h ↦ hbI (Scales.bondsMeeting_mono (sdiff_subset.trans hΛ)
        ((hX.mem_boxBonds hL).1 h).2.1))
      fun h ↦ hbI (Scales.bondsMeeting_mono hW h),
    Scales.complexStraightData_congr ((isUnion_cells_unionSites ℓ X).sdiff
      (Label.isUnion_cells_componentInterior X k)) hU' hin hbY]
  exact (congrFun₂ (toComplex_cubeData_apply 𝔫.cubeTest.hr C ℓ.ord_le U hin) b.1 b.2).symm

end CoreLean.WilsonLoop.Label.IsSmallOld
