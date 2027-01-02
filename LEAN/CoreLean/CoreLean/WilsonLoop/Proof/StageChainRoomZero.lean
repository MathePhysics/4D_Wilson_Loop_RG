module

public import CoreLean.WilsonLoop.Core.StageChainBounds
public import CoreLean.WilsonLoop.Core.StageChainImage
public import CoreLean.WilsonLoop.Core.StageChainInterior
public import CoreLean.WilsonLoop.Core.StageCoordinateField
public import CoreLean.WilsonLoop.Proof.StagePrefixChange
public import CoreLean.WilsonLoop.Proof.StageRoomStep

/-!
# The chain of the stages at small coordinates — `lem:stage-coordinates`(i), (ii)

The chain of the stages (`Label.IsSmallOld.stageChain`) takes the variables of the integral of a
component, at the level `n`, down to its old fields.  Every stage holds with room along the chain
(`Label.IsSmallOld.IsStageChainRoom`) at a point whose coordinates `B_j` are small, in particular
zero, if the data at the last stage have room and a stage passes its room on
(`MinimiserConstants.IsStageRoomStepConstants`, Core `prop:preparatory-tests`(i), (vi)).

Write `V₀` for the data which the chain reads and `x_m` for the image of the point at the level
`h + m`.  The proof goes down the stages with the data `W_m`, which are `V₀` overwritten by `x_m`.
At the stage `m`, with `j = h + m`:

* `W_{m+1}` are the data which the stage reads, with its averages `W` on `𝖼(D_j)`
  (`stageNewData_stageStepPoint`), so the room of `W_{m+1}` is that of the stage;
* `W_m` are the data which the stage reads, with the field `Ψ(W, g_j B_j)` on `𝖻(D_j)`
  (`overwrite_stageStep_eq_stageFieldData`).  The averages of this field are `W`, so the data of the
  stage `m + 1` formed from `W_m` are those of `W_{m+1}`
  (`stageLocalData_stageNext_stageFieldData`);
* the coordinates of `W_m` are `g_j B_j` (`isStageCoordinate_stageFieldData`), so `χ'_j = 1` if
  `g_j ‖B_j‖ ≤ 2 δ'_j`, and the stage passes its room on to `W_m`.

## Main statements

* `Label.IsSmallOld.isStageChainRoom_of_norm_coord_le`: every stage has room along the chain at a
  point with `g_j ‖B_j‖ ≤ 2 δ'_j` whose data at the last stage have room.
* `Label.IsSmallOld.isStageChainRoom_of_coord_eq_zero`: the same at the coordinates `B_j = 0`.

## References

* Core, `lem:stage-coordinates`, `eq:preparatory-field`, `def:preparatory-tests`,
  `def:successive-sequences`, `prop:preparatory-tests`, `thm:fluctuation-coordinates`.
-/

@[expose] public section

open Finset Function

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {m : ℕ}

/-! ### The data along the chain -/

namespace Label.IsSmallOld

variable (𝔫 : StageNumbers C G) (hm : P.oldOrder n + m < n) (V₀ : Data G C.toScales)

omit [CompactSpace G.carrier] in
/-- **The data of the level `h + m + 1` are the data which the stage `j = h + m` reads, with its
averages `W` on `𝖼(D_j)`** (Core, `def:successive-sequences`(ii), `lem:stage-coordinates`): the
variables of the level are those which the stage keeps and those which it takes. -/
theorem stageNewData_stageStepPoint
    (w : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + (m + 1))) :
    ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm (stageStepPoint 𝔫 hm V₀ w).1
        (stageStepPoint 𝔫 hm V₀ w).2.1 =
      V₀.overwrite (ℓ.stageChainIndex P.toOperationParams X (P.oldOrder n + (m + 1))) w := by
  have hidx := ℓ.stageChainIndex_succ_eq (P := P.toOperationParams) (X := X)
    (Nat.le_add_right _ m) hm
  -- at a bond which is not in `𝖼(D_j)` both data are those at the kept variables
  have hoff (b : C.toScales.Bond)
      (hb : .inl b ∉ ℓ.stageInIndex P.toOperationParams X (P.oldOrder n + m) hm) :
      (stageStepPoint 𝔫 hm V₀ w).1.toBond b = (V₀.overwrite _ w).toBond b := by
    by_cases hk : .inl b ∈ ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm
    · exact (V₀.toBond_overwrite_of_mem _ hk).trans
        (V₀.toBond_overwrite_of_mem w (hidx ▸ mem_union_left _ hk)).symm
    · exact (V₀.toBond_overwrite_of_notMem _ hk).trans
        (V₀.toBond_overwrite_of_notMem w (hidx ▸ notMem_union.2 ⟨hk, hb⟩)).symm
  funext i μ y
  rcases eq_or_ne i (P.oldOrder n + m + 1) with rfl | hi
  · rw [stageNewData_succ]
    by_cases hc : (μ, y) ∈ ℓ.stageCoarseBonds P.toOperationParams X (P.oldOrder n + m) hm
    · have hin : .inl ⟨_, μ, y⟩ ∈ ℓ.stageInIndex P.toOperationParams X (P.oldOrder n + m) hm :=
        inl_mem_disjSum.2 (Scales.mk_mem_map_bondMk.2 hc)
      exact (GField.glue_of_mem
        (B := (ℓ.stageCoordinateSets P.toOperationParams X _ hm).coarse) hc).trans
          (V₀.toBond_overwrite_of_mem w (hidx ▸ mem_union_right _ hin)).symm
    · exact (GField.glue_of_notMem hc).trans
        (hoff ⟨_, μ, y⟩ fun h ↦ hc (Scales.mk_mem_map_bondMk.1 (inl_mem_disjSum.1 h)))
  · rw [stageNewData_of_ne hi]
    exact hoff ⟨i, μ, y⟩ fun h ↦ Scales.mk_notMem_map_bondMk hi (inl_mem_disjSum.1 h)

variable {hm V₀} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)

omit [CompactSpace G.carrier] in
/-- **The field which a stage gives, as variables of the chain**: the variable of a bond `b` of
`𝖻(D_j)` is the field at `b`, read on the unit lattice of `T^{(j+1)}`.  The inverse of
`stageOutEquiv_apply`. -/
theorem stageOutEquiv_symm_apply
    (v : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine → G.carrier)
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : .inl ⟨P.oldOrder n + m, b⟩ ∈
      ℓ.stageOutIndex P.toOperationParams X (P.oldOrder n + m) hm)
    (hb' : (b.1, b.2.cast (ℓ.cellNum_eq_of_lt hm)) ∈
      (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine) :
    ((hX.stageOutEquiv 𝔫 hm).symm v ⟨_, hb⟩ : G.carrier) = v ⟨_, hb'⟩ := by
  obtain ⟨x, rfl⟩ := (hX.stageOutEquiv 𝔫 hm).surjective v
  rw [MeasurableEquiv.symm_apply_apply, hX.stageOutEquiv_apply 𝔫 hm]
  have key {b₁ : Fin 4 × Site (C.cellNum (P.oldOrder n + m))} (h : b₁ = b) (h₁) :
      (x ⟨.inl ⟨P.oldOrder n + m, b⟩, hb⟩ : G.carrier) = x ⟨.inl ⟨_, b₁⟩, h₁⟩ := by
    subst h
    rfl
  exact key ((C.unitBond _ (hm.trans_le ℓ.ord_le)).symm_apply_apply b) _

/-- **The data of the level `h + m` are the data which the stage `j = h + m` reads, with the field
`Ψ(W, g_j B)` on `𝖻(D_j)`** (Core, `eq:preparatory-field`), at a point of the domain of the
stage. -/
theorem overwrite_stageStep_eq_stageFieldData
    {w : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG (P.oldOrder n + (m + 1))}
    (hw : (stageStepPoint 𝔫 hm V₀ w).2 ∈
      hX.stageCoordinateDomain hL 𝔫 m hm (stageStepPoint 𝔫 hm V₀ w).1) :
    V₀.overwrite (ℓ.stageChainIndex P.toOperationParams X (P.oldOrder n + m))
        (hX.stageStep hL 𝔫 V₀ m w) =
      ℓ.stageFieldData P.toOperationParams X (P.oldOrder n + m) hm (stageStepPoint 𝔫 hm V₀ w).1
        (hX.stageMap hL 𝔫 m hm (stageStepPoint 𝔫 hm V₀ w).1 (stageStepPoint 𝔫 hm V₀ w).2) := by
  have hidx := ℓ.stageChainIndex_eq (P := P.toOperationParams) (X := X) hm
  have hfine (b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))) :
      (b.1, b.2.cast (ℓ.cellNum_eq_of_lt hm)) ∈
          (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine ↔
        b ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm := by
    rw [hX.fine_stageCoordinateSets]
    exact mem_map' _
  -- at a bond which is not in `𝖻(D_j)` both data are those at the kept variables
  have hoff (b : C.toScales.Bond)
      (hb : .inl b ∉ ℓ.stageOutIndex P.toOperationParams X (P.oldOrder n + m) hm) :
      (V₀.overwrite _ (hX.stageStep hL 𝔫 V₀ m w)).toBond b =
        (stageStepPoint 𝔫 hm V₀ w).1.toBond b := by
    by_cases hk : .inl b ∈ ℓ.stageKeptIndex P.toOperationParams X (P.oldOrder n + m) hm
    · rw [V₀.toBond_overwrite_of_mem _ (hidx ▸ mem_union_left _ hk), hX.stageStep_of_lt hL 𝔫 V₀ hm,
        piFinsetUnionSkew_apply_of_mem_left _ hk (mem_sdiff.1 hk).1]
      symm
      exact V₀.toBond_overwrite_of_mem _ hk
    · exact (V₀.toBond_overwrite_of_notMem _ (hidx ▸ notMem_union.2 ⟨hk, hb⟩)).trans
        (V₀.toBond_overwrite_of_notMem _ hk).symm
  funext i μ y
  rcases eq_or_ne i (P.oldOrder n + m) with rfl | hi
  · by_cases hb : (μ, y) ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm
    · have hout : .inl ⟨_, μ, y⟩ ∈ ℓ.stageOutIndex P.toOperationParams X (P.oldOrder n + m) hm :=
        inl_mem_stageOutIndex.2 (Scales.mk_mem_map_bondMk.2 hb)
      rw [stageFieldData_apply_of_mem ((hfine (μ, y)).2 hb)]
      refine (V₀.toBond_overwrite_of_mem _ (hidx ▸ mem_union_right _ hout)).trans ?_
      rw [hX.stageStep_of_lt hL 𝔫 V₀ hm, piFinsetUnionSkew_apply_of_mem_right _ hout]
      exact (congrFun (hX.eqOn_stageStepMap hL 𝔫 hm V₀ _ hw) _).trans
        (hX.stageOutEquiv_symm_apply 𝔫 _ hout _)
    · rw [stageFieldData_apply_of_notMem ((hfine (μ, y)).not.2 hb)]
      exact hoff ⟨_, μ, y⟩ fun h ↦
        hb (Scales.mk_mem_map_bondMk.1 (inl_mem_stageOutIndex.1 h))
  · rw [stageFieldData_of_ne hi]
    exact hoff ⟨i, μ, y⟩ fun h ↦ Scales.mk_notMem_map_bondMk hi (inl_mem_stageOutIndex.1 h)

end Label.IsSmallOld

/-! ### A stage at a point of its domain -/

namespace MinimiserConstants.IsStageNumbers

open Label Label.IsSmallOld

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {c : ℝ} {𝔫 : StageNumbers C G} {hm : P.oldOrder n + m < n}
  {V : Data G C.toScales}
  {p : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse → G.carrier) ×
    ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
      LieSpace 𝔫.cubeTest.hG)}

/-- **The next data of the field of a stage** (Core, `lem:stage-coordinates`(i),
`def:successive-sequences`(ii)): the averages of the field `Ψ(W, g_j B)` are `W`, so the passage to
the next data writes `W` on `𝖼(D_j)`. -/
theorem stageNext_stageFieldData (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hp : p ∈ hX.stageCoordinateDomain hL 𝔫 m hm V) :
    ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm
        (ℓ.stageFieldData P.toOperationParams X _ hm V (hX.stageMap hL 𝔫 m hm V p)) =
      ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm
        (ℓ.stageFieldData P.toOperationParams X _ hm V (hX.stageMap hL 𝔫 m hm V p)) p.1 := by
  rw [stageNext_eq_stageNewData, cast_stageFieldData_self,
    hN.coarseAverage_glue_stageMap hc hX hL hm V hp]

/-- **The data of the stage `m + 1` formed from the field of the stage `m`** (Core,
`lem:stage-coordinates`(i)): at the data `V` with the field `Ψ(W, g_j B)` on `𝖻(D_j)` they are
those at `V` with `W` on `𝖼(D_j)`, as they do not read the field on `𝖻(D_j)`. -/
theorem stageLocalData_stageNext_stageFieldData (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hp : p ∈ hX.stageCoordinateDomain hL 𝔫 m hm V) :
    hX.stageLocalData hL 𝔫 (m + 1)
        (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm
          (ℓ.stageFieldData P.toOperationParams X _ hm V (hX.stageMap hL 𝔫 m hm V p))) =
      hX.stageLocalData hL 𝔫 (m + 1)
        (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm V p.1) := by
  rw [hN.stageNext_stageFieldData hc hX hL hp]
  exact hX.dependsOnBonds_stageLocalData_stageNewData hL 𝔫 p.1 hX.eqOn_stageFieldData

/-- **The coordinates of the field `Ψ(W, g_j B)` of a stage are `g_j B`** (Core,
`lem:stage-coordinates`(i), (ii), `eq:preparatory-field`): they are coordinates of the data `V`
with this field on `𝖻(D_j)`, where the data of the stage `m + 1` are regular with `a^v_1`. -/
theorem isStageCoordinate_stageFieldData (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hp : p ∈ hX.stageCoordinateDomain hL 𝔫 m hm V)
    (hreg : hX.IsStageRegular hL 𝔫 (m + 1)
      (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm V p.1)) :
    hX.IsStageCoordinate hL 𝔫 m hm
      (ℓ.stageFieldData P.toOperationParams X _ hm V (hX.stageMap hL 𝔫 m hm V p))
      (𝔫.g (P.oldOrder n + m) • p.2) := by
  rw [IsStageCoordinate, ← fluctCoord_stageReference_coarseAverage hN.minimiserSetting,
    cast_stageFieldData_self, hN.coarseAverage_glue_stageMap hc hX hL hm V hp,
    hX.stageReference_stageFieldData, GField.restrict_glue]
  · rfl
  · rwa [IsStageRegular, hN.stageLocalData_stageNext_stageFieldData hc hX hL hp]

/-- **`χ'_j = 1` at the field `Ψ(W, g_j B)` of a stage with `g_j ‖B‖_∞ ≤ 2 δ'_j`** (Core,
`def:preparatory-tests`(iii), `eq:preparatory-field`), where the data of the stage `m + 1` are
regular with `a^v_1`. -/
theorem stageDeviationTest_stageFieldData (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hp : p ∈ hX.stageCoordinateDomain hL 𝔫 m hm V)
    (hreg : hX.IsStageRegular hL 𝔫 (m + 1)
      (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm V p.1))
    (hB : ∀ b, ‖val ((𝔫.g (P.oldOrder n + m) • p.2) b)‖ ≤ 2 * P.δ' (P.oldOrder n + m)) :
    hX.stageDeviationTest hL 𝔫 m hm
      (ℓ.stageFieldData P.toOperationParams X _ hm V (hX.stageMap hL 𝔫 m hm V p)) = 1 := by
  refine (hN.isStageCoordinate_stageFieldData hc hX hL hp hreg).stageDeviationTest_eq_one
    hN.κs_pos ?_ hB
  rwa [IsStageRegular, hN.stageLocalData_stageNext_stageFieldData hc hX hL hp]

/-- **A stage holds with room at small coordinates** (Core, `lem:stage-coordinates`(i), (iii)), if
the data `V^{(m+1)}`, `V` with the averages `W` on `𝖼(D_j)`, have room with a constant below
`2 a_⋆` and `a^v_1`, and `g_j ‖B‖_∞ ≤ 2 δ'_j`, which is below the radius `a_8` of the
coordinates. -/
theorem stageRoom_of_hasStageRoomAt (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {ε₁ : ℝ}
    (h : hX.HasStageRoomAt hL 𝔫 (m + 1) ε₁
      (ℓ.stageNewData P.toOperationParams X (P.oldOrder n + m) hm V p.1))
    (hε₁ : ε₁ < 2 * P.aStar) (ha₁ : ε₁ < 𝔫.cubeTest.a₁v)
    (hB : ∀ b, ‖val ((𝔫.g (P.oldOrder n + m) • p.2) b)‖ ≤ 2 * P.δ' (P.oldOrder n + m)) :
    hX.StageRoom hL 𝔫 hm V p := by
  have hδ := P.δ'_pos (P.oldOrder n + m)
  have hδr := (le_div_iff₀ (by positivity)).1 (hN.δ'_le_radius hm)
  refine ⟨⟨ε₁, hε₁, ha₁, h.isRegularData⟩, h.cascadeFunction_ne_zero,
    ((norm_lieForm_le_iff (by positivity)).2 hB).trans_lt ?_⟩
  nlinarith [Real.pi_gt_three]

end MinimiserConstants.IsStageNumbers

/-! ### The chain -/

namespace Label.IsSmallOld

open MinimiserConstants

variable [NeZero N] {𝔫 : StageNumbers C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {c ε₁ : ℝ}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)

/-- **Every stage has room along the chain at small coordinates** (Core,
`lem:stage-coordinates`(i), (ii), `eq:preparatory-field`, `def:preparatory-tests`).  Let every
stage pass its room on with the constant `ε₁ < 2 a_⋆ ≤ a^v_1` (`PassesStageRoom`;
`prop:preparatory-tests`(i), (vi), see `MinimiserConstants.IsStageRoomStepConstants`).  Let `x` be a
point of the top level whose coordinates satisfy `|g_j| ‖B_j(b)‖ ≤ 2 δ'_j`, and let the data `V₀`
overwritten by `x` have room with `ε₁` at the last stage.  Then every stage holds with room along
the chain at `x`. -/
theorem isStageChainRoom_of_norm_coord_le (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (ha : 2 * P.aStar ≤ K.a₁v) (hε₁ : ε₁ < 2 * P.aStar)
    (hstep : hX.PassesStageRoom hL 𝔫 ε₁) (V₀ : Data G C.toScales)
    (x : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG
      (P.oldOrder n + (n - P.oldOrder n)))
    (hB : ∀ i b (hb : .inr ⟨i, b⟩ ∈ ℓ.stageChainIndex P.toOperationParams X
      (P.oldOrder n + (n - P.oldOrder n))),
        |𝔫.g i| * ‖val (x ⟨.inr ⟨i, b⟩, hb⟩ : LieSpace 𝔫.cubeTest.hG)‖ ≤ 2 * P.δ' i)
    (htop : hX.HasStageRoomAt hL 𝔫 (n - P.oldOrder n) ε₁ (V₀.overwrite _ x)) :
    hX.IsStageChainRoom hL 𝔫 V₀ x := by
  have ha₁ : ε₁ < 𝔫.cubeTest.a₁v := hN.minimiserSetting.a₁v_eq ▸ hε₁.trans_le ha
  -- the coordinates which a stage takes are those of `x`
  have hcoord (m : ℕ) (hm : P.oldOrder n + m < n) (b) :
      ‖val ((𝔫.g (P.oldOrder n + m) •
        (stageStepPoint 𝔫 hm V₀ (hX.stageChain hL 𝔫 V₀ (m + 1) x)).2.2) b)‖ ≤
          2 * P.δ' (P.oldOrder n + m) := by
    obtain ⟨b, hb'⟩ := b
    obtain ⟨b, hb, rfl⟩ := exists_mem_stageStarBonds ⟨b, hb'⟩
    have hi : .inr ⟨P.oldOrder n + m, b⟩ ∈
        ℓ.stageChainIndex P.toOperationParams X (P.oldOrder n + (n - P.oldOrder n)) :=
      inr_mk_mem_stageChainIndex.2 (mem_stageChainStars.2
        ⟨⟨Nat.le_add_right _ _, by omega, hm⟩, hb⟩)
    have h : (stageStepPoint 𝔫 hm V₀ (hX.stageChain hL 𝔫 V₀ (m + 1) x)).2.2 ⟨_, hb'⟩ = x ⟨_, hi⟩ :=
      hX.stageStepPoint_stagePrefix_apply hL V₀ (by omega) x (by omega) hm hb hb' hi
    rw [Pi.smul_apply, map_smul, norm_smul, Real.norm_eq_abs, h]
    exact hB _ b _
  -- a stage has room if the data of the level above it have
  have hroom (m : ℕ) (hm : P.oldOrder n + m < n)
      (h : hX.HasStageRoomAt hL 𝔫 (m + 1) ε₁ (V₀.overwrite _ (hX.stageChain hL 𝔫 V₀ (m + 1) x))) :
      hX.StageRoom hL 𝔫 hm (stageStepPoint 𝔫 hm V₀ (hX.stageChain hL 𝔫 V₀ (m + 1) x)).1
        (stageStepPoint 𝔫 hm V₀ (hX.stageChain hL 𝔫 V₀ (m + 1) x)).2 := by
    rw [← stageNewData_stageStepPoint 𝔫 hm] at h
    exact hN.stageRoom_of_hasStageRoomAt h hε₁ ha₁ (hcoord m hm)
  -- the data of every level have room
  have hdata (m : ℕ) (hm : m ≤ n - P.oldOrder n) :
      hX.HasStageRoomAt hL 𝔫 m ε₁ (V₀.overwrite _ (hX.stageChain hL 𝔫 V₀ m x)) := by
    induction hm using Nat.decreasingInduction with
    | self => rwa [hX.stageChain_self hL 𝔫 V₀]
    | of_succ m hm ih =>
      have hm' : P.oldOrder n + m < n := by omega
      have hp := (hroom m hm' ih).mem_stageCoordinateDomain
      rw [← stageNewData_stageStepPoint 𝔫 hm'] at ih
      rw [hX.stageChain_of_lt hL 𝔫 V₀ hm, comp_apply,
        overwrite_stageStep_eq_stageFieldData 𝔫 hX hL hp]
      refine hstep m hm' _ ((hasStageRoomAt_congr
        (hN.stageLocalData_stageNext_stageFieldData hc hX hL hp)).2 ih) ?_
      exact (hN.stageDeviationTest_stageFieldData hc hX hL hp (ih.isRegularData.mono ha₁.le)
        (hcoord m hm')).trans_ne one_ne_zero
  exact fun m hm ↦ hroom m hm (hdata (m + 1) (by omega))

/-- **Every stage has room along the chain at the coordinates zero** (Core,
`lem:stage-coordinates`(i), (ii), `eq:preparatory-field`, `def:preparatory-tests`):
`isStageChainRoom_of_norm_coord_le` at a point `x` of the top level whose coordinates `B_j` are
zero.  There the field of each stage is the reference field `V^{(j)}_X` and `χ'_j = 1`. -/
theorem isStageChainRoom_of_coord_eq_zero (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    (hc : K.IsStageConstant hr hG c) (ha : 2 * P.aStar ≤ K.a₁v) (hε₁ : ε₁ < 2 * P.aStar)
    (hstep : hX.PassesStageRoom hL 𝔫 ε₁) (V₀ : Data G C.toScales)
    (x : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG
      (P.oldOrder n + (n - P.oldOrder n)))
    (h0 : ∀ b (hb : .inr b ∈ ℓ.stageChainIndex P.toOperationParams X
      (P.oldOrder n + (n - P.oldOrder n))), x ⟨.inr b, hb⟩ = (0 : LieSpace 𝔫.cubeTest.hG))
    (htop : hX.HasStageRoomAt hL 𝔫 (n - P.oldOrder n) ε₁ (V₀.overwrite _ x)) :
    hX.IsStageChainRoom hL 𝔫 V₀ x := by
  refine hX.isStageChainRoom_of_norm_coord_le hL hN hc ha hε₁ hstep V₀ x (fun i b hb ↦ ?_) htop
  rw [h0 _ hb, map_zero, norm_zero, mul_zero]
  exact (mul_pos two_pos (P.δ'_pos i)).le

end Label.IsSmallOld

end CoreLean.WilsonLoop
