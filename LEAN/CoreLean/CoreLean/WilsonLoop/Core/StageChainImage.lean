module

public import CoreLean.WilsonLoop.Core.StageChainLocalData

/-!
# The data of the stages in the image of the chain of the stages

The chain of the stages (`Label.IsSmallOld.stageChain`) carries the variables of the level
`h + (n - h)` (the coordinates of the stages and the outer variables) down to the old fields of the
level `h`.  Where the tests of the stages do not vanish on the successive data `V^{(m)}` of a datum
`V` (Core, def:successive-sequences), the old fields of `V` are the image of a point of the domain
of the chain: at the stage `m`, the point of the coordinate domain is the coarse average of
`V^{(m)}` with the scaled coordinate of `V^{(m)}` (`Label.IsSmallOld.stageCoordinatePoint`), whose
image under the map of the stage is the field of `V^{(m)}` at the level `h + m` (Core,
lem:stage-coordinates (ii), (iii), and eq:preparatory-field).  The step of the chain replaces these
fields by the data of the next stage, and the chain lifts step by step
(`Function.subset_image_chainDomain`).

## Main definitions

* `Label.stageChainFieldSet`: the variables of a level of the chain whose fields are those of a
  datum.
* `Label.IsSmallOld.stageCoordinatePoint`: the coarse average and the scaled coordinate of a datum.

## Main statements

* `MinimiserConstants.IsStageNumbers.stageMap_stageCoordinatePoint`: the map of a stage sends this
  point to the field of the datum.
* `MinimiserConstants.IsStageNumbers.exists_stageStep_eq`: a step of the chain reaches the
  variables with the fields of `V^{(m)}` from those with the fields of `V^{(m+1)}`.
* `MinimiserConstants.IsStageNumbers.mem_image_stageChain`: the old fields of a datum whose tests
  of the stages do not vanish are in the image of the chain of the stages.

## References

* Core (`BALABAN_CORE.tex`), lem:stage-coordinates, def:successive-sequences,
  eq:preparatory-field.
-/

@[expose] public section

open Finset MeasureTheory Function

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx) {G : GaugeGroup N} (hG : G.LieInput)

/-- **The variables of the level `s` whose fields are the data `V`**: the variables of the chain
of the stages at the level `s` with the datum of `V` at the bond of every field. -/
def stageChainFieldSet (s : ℕ) (V : Data G C.toScales) : Set (ℓ.stageChainSpace P X hG s) :=
  {z | ∀ b (hb : .inl b ∈ ℓ.stageChainIndex P X s), (z ⟨.inl b, hb⟩ : G.carrier) = V.toBond b}

namespace IsSmallOld

variable {ℓ X} [CompactSpace G.carrier] {P : ROperationParams}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {m : ℕ}
  (hm : P.oldOrder n + m < n)

omit [CompactSpace G.carrier] in
/-- **The field which a stage gives, on the bonds of `𝖻(D_j)`**: the variable of the bond of
`𝖻(D_j)` read on the unit lattice of `T^{(j+1)}`. -/
theorem stageOutEquiv_apply
    (x : (i : ℓ.stageOutIndex P.toOperationParams X (P.oldOrder n + m) hm) →
      FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i.1)
    (b : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine) :
    hX.stageOutEquiv 𝔫 hm x b = (x ⟨.inl ⟨P.oldOrder n + m,
      (C.unitBond _ (hm.trans_le ℓ.ord_le)).symm b⟩, by
        obtain ⟨b, hb⟩ := b
        rw [hX.fine_stageCoordinateSets] at hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
        simp only [inl_mem_stageOutIndex, Equiv.coe_toEmbedding, Equiv.symm_apply_apply,
          Scales.mk_mem_map_bondMk, ha]⟩ : G.carrier) := by
  obtain ⟨b, hb⟩ := b
  have hb' := hb
  rw [hX.fine_stageCoordinateSets] at hb'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb'
  have e1 : MeasurableEquiv.piFinsetMap (fun _ ↦ G.carrier) (C.bondMk _) _
      (MeasurableEquiv.piFinsetMap (FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond) Embedding.inl _ x)
      = fun c ↦ x ⟨.inl (C.bondMk _ c.1),
        Finset.mem_map_of_mem Embedding.inl (Finset.mem_map_of_mem (C.bondMk _) c.2)⟩ := rfl
  change MeasurableEquiv.finsetPiCongr G.carrier (hX.fine_stageCoordinateSets _ hm).symm
    ((MeasurableEquiv.piFinsetMap (fun _ ↦ G.carrier)
      (C.unitBond _ (hm.trans_le ℓ.ord_le)).toEmbedding _).symm
        (MeasurableEquiv.piFinsetMap (fun _ ↦ G.carrier) (C.bondMk _) _
          (MeasurableEquiv.piFinsetMap (FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond)
            Embedding.inl _ x))) ⟨_, hb⟩ = _
  rw [e1, MeasurableEquiv.finsetPiCongr_apply]
  dsimp only
  refine (MeasurableEquiv.piFinsetMap_symm_apply _ _).trans ?_
  congr
  exact congrArg (Sigma.mk _) ((C.unitBond _ _).symm_apply_apply a).symm

/-- **The averages and the coordinates of the field of a stage** (Core, `eq:preparatory-field`,
`def:preparatory-tests`(v)): at the data `V`, the averages `W = M(V_j)` on `𝖼(D_j)` and the
coordinates `B_j = g_j⁻¹ (g_j B_j)` on `D*_j`, `j = h + m`. -/
def stageCoordinatePoint (V : Data G C.toScales) :
    ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) ×
      ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
        GaugeGroup.LieSpace 𝔫.cubeTest.hG) :=
  (coarseAverage 𝔫.cubeTest.hr _ ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)),
    (𝔫.g (P.oldOrder n + m))⁻¹ • hX.stageScaledCoordinate hL 𝔫 m hm V)

end IsSmallOld

end Label

namespace MinimiserConstants

open Label Label.IsSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ} {eMc : ℕ}
  {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {m : ℕ}

/-- **The averages and the coordinates of the field of a stage lie in the domain of its
coordinates** (Core, `lem:stage-coordinates`(ii), (iii)), at data `V` at which `φ_m χ'_j` does not
vanish: `W = M(V_j) ∈ 𝒲` and `g_j ‖B_j‖_∞ ≤ a_8/4`. -/
theorem IsStageNumbers.stageCoordinatePoint_mem_stageCoordinateDomain
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n) {V : Data G C.toScales}
    (h₁ : hX.stageFactor hL 𝔫 m hm V ≠ 0) (h₂ : hX.stageDeviationTest hL 𝔫 m hm V ≠ 0) :
    hX.stageCoordinatePoint hL 𝔫 hm V ∈ hX.stageCoordinateDomain hL 𝔫 m hm V := by
  refine ⟨(hX.stageFactor_ne_zero_iff hL 𝔫).1 h₁, ?_⟩
  rw [stageCoordinateBall, Set.mem_ofPred_eq, stageCoordinatePoint,
    smul_inv_smul₀ (hN.g_pos hm).ne']
  exact (norm_lieForm_stageScaledCoordinate_le hN.κs_pos hN.κs_le (hN.δ'_le_radius hm) h₂).trans
    (by linarith [fluctCoordRadius_pos 𝔫.cubeTest.hr.pos C.L_pos])

/-- **`eq:preparatory-field` at the averages and the coordinates of the field of a stage** (Core,
`lem:stage-coordinates`(ii)): at data `V` at which `φ_m χ'_j` does not vanish, the map of the
coordinates of the stage gives the field `V_j` on `𝖻(D_j)` at `W = M(V_j)` and `B_j`. -/
theorem IsStageNumbers.stageMap_stageCoordinatePoint (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) {V : Data G C.toScales}
    (h₁ : hX.stageFactor hL 𝔫 m hm V ≠ 0) (h₂ : hX.stageDeviationTest hL 𝔫 m hm V ≠ 0) :
    hX.stageMap hL 𝔫 m hm V (hX.stageCoordinatePoint hL 𝔫 hm V) =
      GField.restrict _ ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)) := by
  rw [stageMap, stageCoordinatePoint, smul_inv_smul₀ (hN.g_pos hm).ne']
  exact hc.isStageFieldConstant 𝔫 hN.minimiserSetting hN.usesMeanTransports hN.κs_pos hN.κs_le hX
    hL hm V hN.two_mul_aStar_le (hN.δ'_le hm) h₁ h₂

/-- **The stage `h + m` lifts the variables of the level `h + m` at the data `V`** (Core,
`lem:stage-coordinates`(ii), `eq:preparatory-field`): at data `V` at which `φ_m χ'_j` does not
vanish, a point `z` of the level `h + m` whose fields are the data `V` is the image under the stage
of a point of its domain whose fields are the next data `V⁺ = stageNext V`: the variables which the
stage keeps are those of `z`, the averages are `M(V_j)` and the coordinates are `B_j`
(`stageCoordinatePoint`).  The stage reads the data `V₀` of the chain, which agree with `V` where
it reads them (`stageDataReadBonds`). -/
theorem IsStageNumbers.exists_stageStep_eq (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) {V₀ V : Data G C.toScales}
    (hV : Set.EqOn V₀.toBond V.toBond (hX.stageDataReadBonds hL m hm))
    (h₁ : hX.stageFactor hL 𝔫 m hm V ≠ 0) (h₂ : hX.stageDeviationTest hL 𝔫 m hm V ≠ 0)
    {z : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m)}
    (hz : z ∈ ℓ.stageChainFieldSet P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m) V) :
    ∃ w ∈ hX.stageStepSet hL 𝔫 V₀ m ∩ ℓ.stageChainFieldSet P.toOperationParams X 𝔫.cubeTest.hG
        (P.oldOrder n + (m + 1)) (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr _ hm V),
      hX.stageStep hL 𝔫 V₀ m w = z := by
  classical
  set e := Equiv.piFinsetUnionSplit (α := fun i ↦ FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i)
    (ℓ.stageChainIndex_succ_eq (Nat.le_add_right _ m) hm)
    (ℓ.disjoint_stageKeptIndex_stageInIndex hm)
  set e' := Equiv.piFinsetUnionSplit (α := fun i ↦ FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i)
    (ℓ.stageChainIndex_eq hm) (ℓ.disjoint_stageKeptIndex_stageOutIndex hm)
  set q := (stageInEquiv 𝔫 hm).symm (hX.stageCoordinatePoint hL 𝔫 hm V)
  -- the stage reads the data `V` at the kept variables of `z`
  have hread : Set.EqOn (V₀.overwrite _ (e' z).1).toBond V.toBond (hX.stageReadBonds hL m hm) := by
    intro b hb
    by_cases hk : .inl b ∈ ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm
    · rw [Data.toBond_overwrite_of_mem _ _ hk]
      exact hz b _
    · rw [Data.toBond_overwrite_of_notMem _ _ hk]
      exact hV ⟨hb, hk⟩
  have hdom : (stageInEquiv 𝔫 hm) q ∈
      hX.stageCoordinateDomain hL 𝔫 m hm (V₀.overwrite _ (e' z).1) := by
    rw [hX.dependsOnBonds_stageCoordinateDomain hL 𝔫 hread, MeasurableEquiv.apply_symm_apply]
    exact hN.stageCoordinatePoint_mem_stageCoordinateDomain hX hL hm h₁ h₂
  refine ⟨e.symm ((e' z).1, q), ⟨?_, ?_⟩, ?_⟩
  · rw [stageStepSet_of_lt, Set.mem_preimage, Equiv.apply_symm_apply]
    exact hdom
  · intro b hb
    by_cases hk : .inl b ∈ ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm
    · -- a kept variable: its field is that of `z`, and the stage does not average there
      rw [Equiv.piFinsetUnionSplit_symm_apply_of_mem_left _ _ _ hk,
        toBond_stageNext_of_notMem _ _ fun ⟨c, hc, h⟩ ↦ Finset.disjoint_left.1
          (ℓ.disjoint_stageKeptIndex_stageInIndex hm) hk (by
            simp only [← h, stageInIndex, Finset.inl_mem_disjSum, Scales.mk_mem_map_bondMk]
            exact hc)]
      exact hz b _
    · -- an average: the average `M(V_j)` of `stageCoordinatePoint`, the datum of `V⁺`
      have hin := (Finset.mem_union.1
        ((ℓ.stageChainIndex_succ_eq (Nat.le_add_right _ m) hm) ▸ hb)).resolve_left hk
      rw [Equiv.piFinsetUnionSplit_symm_apply_of_mem_right _ _ _ hin]
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 (Finset.inl_mem_disjSum.1 hin)
      change (stageInEquiv 𝔫 hm q).1 ⟨c, hc⟩ = _
      rw [MeasurableEquiv.apply_symm_apply, stageNext_eq_stageNewData]
      change _ = ℓ.stageNewData P.toOperationParams X _ hm V _ (P.oldOrder n + m + 1) c.1 c.2
      rw [stageNewData_succ, GField.glue_of_mem (B := (ℓ.stageCoordinateSets _ X _ hm).coarse) hc]
      rfl
  · rw [stageStep_of_lt]
    refine Function.piFinsetUnionSkew_piFinsetUnionSplit_symm_of_eq z q ?_
    rw [hX.eqOn_stageStepMap hL 𝔫 hm V₀ _ hdom, Function.comp_apply, Function.comp_apply,
      MeasurableEquiv.apply_symm_apply, hX.dependsOnBonds_stageMap hL 𝔫 hread,
      hN.stageMap_stageCoordinatePoint hc hX hL hm h₁ h₂, MeasurableEquiv.symm_apply_eq]
    funext b
    rw [hX.stageOutEquiv_apply 𝔫 hm, GField.restrict_apply, GField.cast_apply_eq]
    exact (hz ⟨_, (C.unitBond _ (hm.trans_le ℓ.ord_le)).symm b⟩ _).symm

/-- **The data of the stages lie in the image of the composite of the stages** (Core,
`lem:stage-coordinates`(ii) at the stages `h, …, n - 1`, chained as in (iii)): at data `V` of the
label at which `φ_m χ'_{h+m}` does not vanish at the data `V^{(m)}` of every stage, the data of `V`
on the bonds of the data of the stages (`stageHaarIndex`), as the variables of the level `h`
(`stageOldEquiv`), are the image under the composite of the stages at `V` of a point of its domain.
Going up the stages, the point of the level `h + m` has the fields of `V^{(m)}`, and the stage
`h + m` lifts it to the point of the level `h + m + 1` with the fields of `V^{(m+1)}`
(`exists_stageStep_eq`); the stages read the data of the label where they agree with `V^{(m)}`
(`eqOn_stageData_stageDataReadBonds`). -/
theorem IsStageNumbers.mem_image_stageChain (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (V : Data G C.toScales)
    (ht : ∀ m (hm : P.oldOrder n + m < n),
      hX.stageFactor hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0 ∧
        hX.stageDeviationTest hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0) :
    (hX.stageOldEquiv 𝔫.cubeTest.hG).symm
        (fun k ↦ V.toBond (ℓ.stageHaarBond P.toOperationParams X k)) ∈
      hX.stageChain hL 𝔫 V 0 '' hX.stageChainDomain hL 𝔫 V := by
  refine Function.subset_image_chainDomain (X := fun m ↦ ℓ.stageChainSpace P.toOperationParams X
      𝔫.cubeTest.hG (P.oldOrder n + m)) (hX.stageChain_self hL 𝔫 V)
    (fun m hm ↦ hX.stageChain_of_lt hL 𝔫 V hm)
    (A := fun m ↦ ℓ.stageChainFieldSet P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m)
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)) ?_ (Nat.zero_le _) ?_
  · intro m hmN z hz
    have hm : P.oldOrder n + m < n := by omega
    rw [stageData_succ hm]
    exact hN.exists_stageStep_eq hc hX hL hm
      (hX.eqOn_stageData_stageDataReadBonds hL 𝔫.cubeTest.hr V hm).symm (ht m hm).1 (ht m hm).2 hz
  · intro b hb
    obtain ⟨k, hk⟩ := hX.stageHaarIndexEquiv.surjective ⟨.inl b, hb⟩
    obtain rfl : ℓ.stageHaarBond P.toOperationParams X k = b :=
      Sum.inl_injective (congrArg Subtype.val hk)
    exact hX.stageOldEquiv_symm_apply _ _ k

end MinimiserConstants

end WilsonLoop

end CoreLean
