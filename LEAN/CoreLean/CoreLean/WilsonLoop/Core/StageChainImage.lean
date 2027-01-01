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

Conversely, on the domain of the chain the averages `W` of a stage are those of the field
`Ψ(W, g_j B)` which it gives (Core, `thm:fluctuation-coordinates`(i)); so if the image of a point at
the level `h` has the fields of `V`, its image at the level `h + m` has the fields of `V^{(m)}`
(`Function.apply_mem_of_mem_chainDomain`).  At the level `n` this identifies the field on the slab,
a variable of the integral of the component, with the averages of the data of the stages.

## Main definitions

* `Label.stageChainFieldSet`: the variables of a level of the chain whose fields are those of a
  datum.
* `Label.IsSmallOld.stageCoordinatePoint`: the coarse average and the scaled coordinate of a datum.

## Main statements

* `Label.IsSmallOld.exists_stageStep_split`: the kept fields and the chart point of a step whose
  image has the fields of a given datum.
* `Label.IsSmallOld.mem_stageChainFieldSet_stageNext_iff`: the variables of the next level with the
  fields of the next data: the kept fields and the averages of the stage.
* `MinimiserConstants.IsStageNumbers.stageMap_stageCoordinatePoint`: the map of a stage sends this
  point to the field of the datum.
* `MinimiserConstants.IsStageNumbers.exists_stageStep_eq`: a step of the chain reaches the
  variables with the fields of `V^{(m)}` from those with the fields of `V^{(m+1)}`.
* `MinimiserConstants.IsStageNumbers.mem_image_stageChain`: the old fields of a datum whose tests
  of the stages do not vanish are in the image of the chain of the stages.
* `MinimiserConstants.IsStageNumbers.coarseAverage_glue_stageMap`: the averages of the field which
  a stage gives are the averages `W` of its point (`thm:fluctuation-coordinates`(i)).
* `MinimiserConstants.IsStageNumbers.mem_stageChainFieldSet_of_stageStep_mem`,
  `MinimiserConstants.IsStageNumbers.stageChain_mem_stageChainFieldSet`: conversely, along the
  domain of the chain the variables have the fields of the successive data of the data which the
  chain gives at the level `h`.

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

variable {ℓ P X hG} in
@[simp]
theorem mem_stageChainFieldSet {s : ℕ} {V : Data G C.toScales} {z : ℓ.stageChainSpace P X hG s} :
    z ∈ ℓ.stageChainFieldSet P X hG s V ↔
      ∀ b (hb : .inl b ∈ ℓ.stageChainIndex P X s), (z ⟨.inl b, hb⟩ : G.carrier) = V.toBond b :=
  Iff.rfl

variable {ℓ P X} in
/-- **The data on the bonds of the data of the stages have the fields of the data** at the level
`h`, where every variable is a field (`stageOldEquiv`). -/
theorem IsSmallOld.stageOldEquiv_symm_mem_stageChainFieldSet (hX : ℓ.IsSmallOld P X)
    (V : Data G C.toScales) :
    (hX.stageOldEquiv hG).symm (fun k ↦ V.toBond (ℓ.stageHaarBond P X k)) ∈
      ℓ.stageChainFieldSet P X hG (P.oldOrder n) V := by
  intro b hb
  obtain ⟨k, hk⟩ := hX.stageHaarIndexEquiv.surjective ⟨.inl b, hb⟩
  obtain rfl : ℓ.stageHaarBond P X k = b := Sum.inl_injective (congrArg Subtype.val hk)
  exact hX.stageOldEquiv_symm_apply hG _ k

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

omit [CompactSpace G.carrier] in
/-- **The data of a stage, overwritten by kept variables with the fields of `V`, agree with `V`
where the stage reads them**, if the data agree with `V` on the bonds which the stage reads off the
kept variables (`stageDataReadBonds`). -/
theorem eqOn_overwrite_stageReadBonds {V₀ V : Data G C.toScales}
    (hV : Set.EqOn V₀.toBond V.toBond (hX.stageDataReadBonds hL m hm))
    {p : (i : ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm) →
      FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i.1}
    (hp : ∀ b (hk : .inl b ∈ ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm),
      (p ⟨.inl b, hk⟩ : G.carrier) = V.toBond b) :
    Set.EqOn (V₀.overwrite _ p).toBond V.toBond (hX.stageReadBonds hL m hm) := by
  intro b hb
  by_cases hk : .inl b ∈ ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm
  · rw [Data.toBond_overwrite_of_mem _ _ hk]
    exact hp b hk
  · rw [Data.toBond_overwrite_of_notMem _ _ hk]
    exact hV ⟨hb, hk⟩

/-- Split a point of the domain of a stage whose image has the fields of `V` (Core,
`lem:stage-coordinates`, `eq:preparatory-field`). The kept fields agree with `V`, and the
remaining variables give a point of the chart at `V` mapping to `V_j` on `𝖻(D_j)`. The chain
datum need only agree with `V` on the bonds read outside the kept variables. -/
theorem exists_stageStep_split {V₀ V : Data G C.toScales}
    (hV : Set.EqOn V₀.toBond V.toBond (hX.stageDataReadBonds hL m hm))
    {w : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + (m + 1))}
    (hw : w ∈ hX.stageStepSet hL 𝔫 V₀ m)
    (hz : hX.stageStep hL 𝔫 V₀ m w ∈
      ℓ.stageChainFieldSet P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m) V) :
    ∃ q : ℓ.stageStepSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m) hm,
      (Equiv.piFinsetUnionSplit (α := fun i ↦ FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i)
        (ℓ.stageChainIndex_succ_eq (Nat.le_add_right _ m) hm)
        (ℓ.disjoint_stageKeptIndex_stageInIndex hm)).symm q = w ∧
      (∀ b (hk : .inl b ∈ ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm),
        (q.1 ⟨.inl b, hk⟩ : G.carrier) = V.toBond b) ∧
      stageInEquiv 𝔫 hm q.2 ∈ hX.stageCoordinateDomain hL 𝔫 m hm V ∧
      hX.stageMap hL 𝔫 m hm V (stageInEquiv 𝔫 hm q.2) =
        GField.restrict _ ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)) := by
  set e := Equiv.piFinsetUnionSplit (α := fun i ↦ FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i)
    (ℓ.stageChainIndex_succ_eq (Nat.le_add_right _ m) hm)
    (ℓ.disjoint_stageKeptIndex_stageInIndex hm)
  obtain ⟨⟨k, q⟩, rfl⟩ := e.symm.surjective w
  rw [hX.stageStep_of_lt hL 𝔫 V₀ hm, piFinsetUnionSkew_piFinsetUnionSplit_symm] at hz
  rw [hX.stageStepSet_of_lt hL 𝔫 V₀ hm, Set.mem_preimage, Equiv.apply_symm_apply] at hw
  -- The kept fields are those of `V`.
  have hkept : ∀ b (hk : .inl b ∈ ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm),
      (k ⟨.inl b, hk⟩ : G.carrier) = V.toBond b := fun b hk ↦ by
    have h := hz b ((Finset.subset_union_left.trans (ℓ.stageChainIndex_eq hm).ge) hk)
    rwa [Equiv.piFinsetUnionSplit_symm_apply_of_mem_left _ _ _ hk] at h
  -- Overwriting the chain datum now gives the fields of `V` on all the bonds the stage reads.
  have hread : Set.EqOn (V₀.overwrite _ k).toBond V.toBond (hX.stageReadBonds hL m hm) :=
    hX.eqOn_overwrite_stageReadBonds hL 𝔫 hm hV hkept
  refine ⟨(k, q), rfl, hkept, ?_, ?_⟩
  · rw [← hX.dependsOnBonds_stageCoordinateDomain hL 𝔫 hread]
    exact hw
  · -- Read the output variables on the fine bonds of the stage.
    have h := hX.eqOn_stageStepMap hL 𝔫 hm V₀ k (show q ∈ Prod.mk k ⁻¹' _ from hw)
    rw [Function.comp_apply, Function.comp_apply] at h
    rw [← hX.dependsOnBonds_stageMap hL 𝔫 hread]
    apply (hX.stageOutEquiv 𝔫 hm).symm.injective
    rw [← h, MeasurableEquiv.eq_symm_apply]
    funext b
    rw [hX.stageOutEquiv_apply 𝔫 hm, GField.restrict_apply, GField.cast_apply_eq]
    generalize_proofs _ hout
    have h' := hz _ ((Finset.subset_union_right.trans (ℓ.stageChainIndex_eq hm).ge) hout)
    rwa [Equiv.piFinsetUnionSplit_symm_apply_of_mem_right _ _ _ hout] at h'

/-- **The variables of the level `h + m + 1` with the fields of the next data** (Core,
`def:successive-sequences`(ii)): the variables with the kept variables `k` and the variables `q`
which the stage `h + m` takes have the fields of `V⁺ = stageNext V` if and only if the kept fields
are those of `V` and the averages of `q` are `M(V_j)` on `𝖼(D_j)`. -/
theorem mem_stageChainFieldSet_stageNext_iff {V : Data G C.toScales}
    (k : (i : ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm) →
      FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i.1)
    (q : (i : ℓ.stageInIndex P.toOperationParams X (P.oldOrder n + m) hm) →
      FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i.1) :
    (Equiv.piFinsetUnionSplit (α := fun i ↦ FieldOrCoord G 𝔫.cubeTest.hG C.toScales.Bond i)
        (ℓ.stageChainIndex_succ_eq (Nat.le_add_right _ m) hm)
        (ℓ.disjoint_stageKeptIndex_stageInIndex hm)).symm (k, q) ∈
      ℓ.stageChainFieldSet P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + (m + 1))
        (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr _ hm V) ↔
    (∀ b (hk : .inl b ∈ ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm),
        (k ⟨.inl b, hk⟩ : G.carrier) = V.toBond b) ∧
      (stageInEquiv 𝔫 hm q).1 =
        coarseAverage 𝔫.cubeTest.hr _ ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)) := by
  -- the next data are `V` at a kept bond, which the stage does not average
  have hkept : ∀ b (hk : .inl b ∈ ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm),
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr _ hm V).toBond b = V.toBond b :=
    fun b hk ↦ toBond_stageNext_of_notMem _ _ fun ⟨c, hc, h⟩ ↦ Finset.disjoint_left.1
      (ℓ.disjoint_stageKeptIndex_stageInIndex hm) hk (by
        simp only [← h, stageInIndex, Finset.inl_mem_disjSum, Scales.mk_mem_map_bondMk]
        exact hc)
  -- and the averages `M(V_j)` on `𝖼(D_j)`
  have havg : ∀ c : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse,
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr _ hm V).toBond
          (C.bondMk (P.oldOrder n + m + 1) c.1) =
        coarseAverage 𝔫.cubeTest.hr _ ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)) c := by
    intro c
    rw [stageNext_eq_stageNewData]
    change ℓ.stageNewData P.toOperationParams X _ hm V _ (P.oldOrder n + m + 1) c.1.1 c.1.2 = _
    rw [stageNewData_succ, GField.glue_of_mem (B := (ℓ.stageCoordinateSets _ X _ hm).coarse) c.2]
  have hin : ∀ c : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse,
      .inl (C.bondMk (P.oldOrder n + m + 1) c.1) ∈
        ℓ.stageInIndex P.toOperationParams X (P.oldOrder n + m) hm :=
    fun c ↦ Finset.inl_mem_disjSum.2 (Finset.mem_map_of_mem _ c.2)
  constructor
  · intro hz
    refine ⟨fun b hk ↦ ?_, funext fun c ↦ ?_⟩
    · have h := hz b ((ℓ.stageChainIndex_succ_eq (Nat.le_add_right _ m) hm) ▸
        Finset.mem_union_left _ hk)
      rwa [Equiv.piFinsetUnionSplit_symm_apply_of_mem_left _ _ _ hk, hkept b hk] at h
    · have h := hz _ ((ℓ.stageChainIndex_succ_eq (Nat.le_add_right _ m) hm) ▸
        Finset.mem_union_right _ (hin c))
      rw [Equiv.piFinsetUnionSplit_symm_apply_of_mem_right _ _ _ (hin c), havg c] at h
      exact h
  · rintro ⟨hk, hq⟩ b hb
    by_cases hbk : .inl b ∈ ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm
    · rw [Equiv.piFinsetUnionSplit_symm_apply_of_mem_left _ _ _ hbk, hkept b hbk]
      exact hk b hbk
    · have hbi := (Finset.mem_union.1
        ((ℓ.stageChainIndex_succ_eq (Nat.le_add_right _ m) hm) ▸ hb)).resolve_left hbk
      rw [Equiv.piFinsetUnionSplit_symm_apply_of_mem_right _ _ _ hbi]
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 (Finset.inl_mem_disjSum.1 hbi)
      rw [havg ⟨c, hc⟩, ← hq]
      rfl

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

/-- **`thm:fluctuation-coordinates`(i) for a stage** (Core, `lem:stage-coordinates`(i)): on the
domain of the coordinates of the stage at the data `V`, the averages on `𝖼(D_j)` of the field
`Ψ(W, g_j B)`, taken with the field `V_j` off `𝖻(D_j)`, are `W`. -/
theorem IsStageNumbers.coarseAverage_glue_stageMap (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hm : P.oldOrder n + m < n) (V : Data G C.toScales)
    {p : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) ×
      ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
        GaugeGroup.LieSpace 𝔫.cubeTest.hG)}
    (hp : p ∈ hX.stageCoordinateDomain hL 𝔫 m hm V) :
    coarseAverage 𝔫.cubeTest.hr _ (GField.glue _ (hX.stageMap hL 𝔫 m hm V p)
      ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm))) = p.1 :=
  coarseAverage_glue_fluctCoord C.odd_L (C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le))
    (hN.isReferenceFamily hc hX hL hm V) (mul_fluctCoordRadius_le 𝔫.cubeTest.hr.pos C.L_pos)
    hp.1 hp.2

/-- **The averages of a point of the domain of a stage are those of the field which it gives**
(Core, `lem:stage-coordinates`(i), (ii)): if `Ψ(W, g_j B)` is the field `V_j` on `𝖻(D_j)`, then `W`
is the average `M(V_j)`. -/
theorem IsStageNumbers.fst_eq_coarseAverage_of_stageMap_eq
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n)
    {V : Data G C.toScales}
    {p : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) ×
      ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
        GaugeGroup.LieSpace 𝔫.cubeTest.hG)}
    (hp : p ∈ hX.stageCoordinateDomain hL 𝔫 m hm V)
    (h : hX.stageMap hL 𝔫 m hm V p =
      GField.restrict _ ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm))) :
    p.1 = coarseAverage 𝔫.cubeTest.hr _ ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)) := by
  rw [← hN.coarseAverage_glue_stageMap hc hX hL hm V hp, h, GField.glue_restrict]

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
  have hread : Set.EqOn (V₀.overwrite _ (e' z).1).toBond V.toBond (hX.stageReadBonds hL m hm) :=
    hX.eqOn_overwrite_stageReadBonds hL 𝔫 hm hV fun b _ ↦ hz b _
  have hdom : (stageInEquiv 𝔫 hm) q ∈
      hX.stageCoordinateDomain hL 𝔫 m hm (V₀.overwrite _ (e' z).1) := by
    rw [hX.dependsOnBonds_stageCoordinateDomain hL 𝔫 hread, MeasurableEquiv.apply_symm_apply]
    exact hN.stageCoordinatePoint_mem_stageCoordinateDomain hX hL hm h₁ h₂
  refine ⟨e.symm ((e' z).1, q), ⟨?_, ?_⟩, ?_⟩
  · rw [stageStepSet_of_lt, Set.mem_preimage, Equiv.apply_symm_apply]
    exact hdom
  · -- the kept fields are those of `z`, and the averages are `M(V_j)` (`stageCoordinatePoint`)
    exact (mem_stageChainFieldSet_stageNext_iff 𝔫 hm _ _).2
      ⟨fun b _ ↦ hz b _, by rw [MeasurableEquiv.apply_symm_apply]; rfl⟩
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
  · exact hX.stageOldEquiv_symm_mem_stageChainFieldSet _ V

/-- **A point of the domain of the stage `h + m` has the fields of the next data** (Core,
`lem:stage-coordinates`(i), (ii), `eq:preparatory-field`): if the stage sends a point `w` of its
domain to a point whose fields are the data `V`, then the fields of `w` are those of
`V⁺ = stageNext V`: the variables which the stage keeps are those of the image, and the averages `W`
are `M(V_j)`, since `Ψ(W, g_j B)` is the field `V_j` on `𝖻(D_j)` and its averages are `W`
(`fst_eq_coarseAverage_of_stageMap_eq`).  The stage reads the data `V₀` of the chain, which agree
with `V` where it reads them (`stageDataReadBonds`).  The converse of `exists_stageStep_eq`. -/
theorem IsStageNumbers.mem_stageChainFieldSet_of_stageStep_mem
    (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hm : P.oldOrder n + m < n)
    {V₀ V : Data G C.toScales}
    (hV : Set.EqOn V₀.toBond V.toBond (hX.stageDataReadBonds hL m hm))
    {w : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + (m + 1))}
    (hw : w ∈ hX.stageStepSet hL 𝔫 V₀ m)
    (hz : hX.stageStep hL 𝔫 V₀ m w ∈
      ℓ.stageChainFieldSet P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m) V) :
    w ∈ ℓ.stageChainFieldSet P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + (m + 1))
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr _ hm V) := by
  obtain ⟨⟨k, q⟩, rfl, hkept, hdom, hmap⟩ := hX.exists_stageStep_split hL 𝔫 hm hV hw hz
  exact (mem_stageChainFieldSet_stageNext_iff 𝔫 hm _ _).2
    ⟨hkept, hN.fst_eq_coarseAverage_of_stageMap_eq hc hX hL hm hdom hmap⟩

/-- **The variables along the composite of the stages have the fields of the successive data**
(Core, `lem:stage-coordinates`(i), (ii), `eq:preparatory-field`, `def:successive-sequences`(ii)):
at a point `y` of the domain of the composite at the data `V` whose image at the level `h` has the
fields of `V`, the image at the level `h + m` has the fields of `V^{(m)}`, going up the stages
(`mem_stageChainFieldSet_of_stageStep_mem`).  At the level `n` the point `y` itself has the fields
of `V^{(n-h)}`: the variables of the integral which are fields, the field on the slab among them,
are the averages of the data of the stages. -/
theorem IsStageNumbers.stageChain_mem_stageChainFieldSet (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (V : Data G C.toScales)
    {y : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG
      (P.oldOrder n + (n - P.oldOrder n))}
    (hy : y ∈ hX.stageChainDomain hL 𝔫 V)
    (h₀ : hX.stageChain hL 𝔫 V 0 y ∈
      ℓ.stageChainFieldSet P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n) V)
    {m : ℕ} (hm : m ≤ n - P.oldOrder n) :
    hX.stageChain hL 𝔫 V m y ∈ ℓ.stageChainFieldSet P.toOperationParams X 𝔫.cubeTest.hG
      (P.oldOrder n + m) (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) := by
  refine Function.apply_mem_of_mem_chainDomain (X := fun m ↦ ℓ.stageChainSpace P.toOperationParams X
      𝔫.cubeTest.hG (P.oldOrder n + m)) (fun m hm ↦ hX.stageChain_of_lt hL 𝔫 V hm)
    (A := fun m ↦ ℓ.stageChainFieldSet P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + m)
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)) ?_ hy h₀ (Nat.zero_le m) hm
  intro m hmN w hw hz
  have hm : P.oldOrder n + m < n := by omega
  rw [stageData_succ hm]
  exact hN.mem_stageChainFieldSet_of_stageStep_mem hc hX hL hm
    (hX.eqOn_stageData_stageDataReadBonds hL 𝔫.cubeTest.hr V hm).symm hw hz

end MinimiserConstants

end WilsonLoop

end CoreLean
