module

public import CoreLean.WilsonLoop.Core.FluctuationCoordinateGauge
public import CoreLean.WilsonLoop.Core.LabelDataBackground
public import CoreLean.WilsonLoop.Core.StageCellGauge
public import CoreLean.WilsonLoop.GaugeGroup.LogChartBall

/-!
# The tests and the gauge of the coordinates of a stage

`Label.IsSmallOld.IsStageCoordinate` is the relation between the data of a stage of the operation
and coordinates `B = g_jB_j` of its field (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`eq:preparatory-field`).  This file proves two consequences which the proof of
`lem:operation-tests` uses.

* On a bond of `D*_j` the field of the stage is `e^{iB(b)}V^{(j)}_X(b)`, and so `‖B‖_∞ < δ'_j`
  implies `χ'_j = 1` and `χ'^{(j)} = 1`.
* A gauge transformation `v` which is constant on the blocks of the last sequence takes coordinates
  of `V` to coordinates `Ad_v B` of `V^v`, where the data of the stage are regular.

## Main definitions

* `CoreLean.WilsonLoop.Label.StageCoordinates.gauge`: the transform `Ad_v B` of coordinates of the
  stages.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.IsStageCoordinate.stageDeviationTest_eq_one`,
  `.stageCoordinateTest_eq_one`: the tests.
* `CoreLean.WilsonLoop.Label.IsSmallOld.IsStageCoordinate.gauge`: the covariance.
* `CoreLean.WilsonLoop.Label.IsSmallOld.isRegularData_stageLocalData_of_realLabelData`: the data of
  all stages are regular if those of `def:label-data` in some gauge are.

## References

* Core, `lem:operation-tests` (its proof, "From `m + 1` to `m`"), `def:preparatory-tests`(iii), (v),
  `def:unit-average`(ii), (iii), `lem:average`(iii).
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.StageCoordinates

variable {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The coordinates of the stages transformed by a gauge transformation `v`** of the fine lattice:
`Ad_{v(b_-)}B_j(b)`, with the value of `v` at the point `b_-` of `T^{(j)}`. -/
def gauge (B : ℓ.StageCoordinates P X hG) (v : Site C.size → G.carrier) :
    ℓ.StageCoordinates P X hG := fun m hm ↦
  lieAd hG _ (v := fun y ↦ (v ((C.cells (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le).centre
    (y.cast (ℓ.cellNum_eq_of_lt hm).symm)) : GLN)) (fun _ ↦ (v _).2) (B m hm)

/-- The norms of the coordinates do not change. -/
theorem norm_val_gauge (B : ℓ.StageCoordinates P X hG) (v : Site C.size → G.carrier) (m : ℕ)
    (hm : P.oldOrder n + m < n) (b) : ‖val (B.gauge v m hm b)‖ = ‖val (B m hm b)‖ :=
  G.opNorm_Ad (v _).2 _

end Label.StageCoordinates

namespace Label.IsSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {m : ℕ}
  {hm : P.oldOrder n + m < n} {V : Data G C.toScales}
  {B : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
    LieSpace 𝔫.cubeTest.hG}

/-! ### The tests -/

/-- **The field of the stage on `D*_j`** (Core, the proof of `lem:operation-tests`):
`V^{(m)}_j(b) = e^{iB(b)}V^{(j)}_X(b)`, as `Ψ` changes a function on `D*_j` on the central bonds
only. -/
theorem IsStageCoordinate.apply_of_mem_stageStarBonds (h : hX.IsStageCoordinate hL 𝔫 m hm V B)
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) :
    ∃ b' : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds,
      V (P.oldOrder n + m) b.1 b.2 =
        expChart (B b') * hX.stageReferenceField hL 𝔫 m hm V b.1 b.2 := by
  have hs : (b.1, b.2.cast (ℓ.cellNum_eq_of_lt hm)) ∈
      (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds := by
    rw [starBonds_stageCoordinateSets]
    exact mem_map_of_mem _ hb
  have h' := congrFun h ⟨_, CoordinateSets.starBonds_subset _ hs⟩
  rw [fluctCoord_apply_of_mem_starBonds _ _ _ hs, GField.restrict_apply, GField.cast_apply_cast,
    GField.cast_apply_cast] at h'
  exact ⟨⟨_, hs⟩, h'.symm⟩

/-- **`χ'_j = 1` where `g_j‖B_j‖_∞ ≤ 2δ'_j`** (Core, the proof of `lem:operation-tests`):
`f'_j ≤ sup_b g_j‖B_j(b)‖`, and `χ̄` is one on `[0, 1]`. -/
theorem IsStageCoordinate.stageDeviationTest_eq_one (h : hX.IsStageCoordinate hL 𝔫 m hm V B)
    (hκ : 0 < 𝔫.κs) (hreg : hX.IsStageRegular hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm V))
    (hB : ∀ b, ‖val (B b)‖ ≤ 2 * P.δ' (P.oldOrder n + m)) :
    hX.stageDeviationTest hL 𝔫 m hm V = 1 := by
  classical
  have hδ := P.δ'_pos (P.oldOrder n + m)
  rw [stageDeviationTest, ite_eq_left hreg]
  refine softChi_eq_one hκ (ENNReal.div_le_of_le_mul ?_)
  rw [one_mul]
  refine bondsDeviation_le_iff.2 fun b hb ↦ (bondDeviation_le_ofReal_iff (by positivity)).2 ?_
  obtain ⟨b', hb'⟩ := h.apply_of_mem_stageStarBonds hb
  rw [hb', mul_inv_cancel_right]
  exact (norm_expChart_sub_one_le _).trans (hB b')

/-- **`χ'^{(j)} = 1` where `g_j‖B_j‖_∞ < δ'_j ≤ log 2`** (Core, `def:preparatory-tests`(v)): the
test reads the coordinates which the data have, and these are `B`. -/
theorem IsStageCoordinate.stageCoordinateTest_eq_one (h : hX.IsStageCoordinate hL 𝔫 m hm V B)
    (hκ : 0 < 𝔫.κs) (hreg : hX.IsStageRegular hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm V))
    (hδ : P.δ' (P.oldOrder n + m) ≤ Real.log 2)
    (hB : ∀ b, ‖val (B b)‖ < P.δ' (P.oldOrder n + m)) :
    hX.stageCoordinateTest hL 𝔫 m hm V = 1 := by
  classical
  have hδ₀ := P.δ'_pos (P.oldOrder n + m)
  refine ite_eq_left ⟨?_, fun b hb ↦ ?_⟩
  · rw [h.stageDeviationTest_eq_one hκ hreg fun b ↦ (hB b).le.trans (by linarith)]
    exact one_ne_zero
  · obtain ⟨b', hb'⟩ := h.apply_of_mem_stageStarBonds hb
    rw [bondLog, hb', mul_inv_cancel_right, Average.logU,
      LieSpace.smul_logM_expChart ((mem_chartBall _).2 ((hB b').trans_le hδ))]
    exact hB b'

/-! ### The gauge transformations -/

omit [CompactSpace G.carrier] in
/-- **The transport of a gauge transform** along an equality of sizes is the gauge transform of the
transport, with the gauge transformation at the site transported back; unlike `GField.cast_gauge` it
needs no `NeZero`. -/
theorem _root_.CoreLean.WilsonLoop.GField.cast_gauge_eq {n₁ n₂ : ℕ} (e : n₁ = n₂) (V : GField G n₁)
    (u : Site n₁ → G.carrier) :
    (V.gauge u).cast e = (V.cast e).gauge fun y ↦ u (y.cast e.symm) := by
  subst e
  rfl

variable (hX hL 𝔫) in
omit [CompactSpace G.carrier] in
/-- **A function which is constant on the blocks of the last sequence is so on those of every
stage** (Core, `def:successive-sequences`): the sequence of a stage, localised to `X`, has the
smaller domains. -/
theorem cellGauge_stageLocalSeq_eq {v : Site C.size → G.carrier}
    (hv : (hX.stageSeq hL P.depth).cellGauge v = v) (l : ℕ) :
    (hX.stageLocalSeq hL 𝔫 l).cellGauge v = v := by
  funext x
  have hsc : (hX.stageLocalSeq hL 𝔫 l).toDomSeq.sc x ≤ (hX.stageSeq hL P.depth).toDomSeq.sc x := by
    refine ((hX.stageSeq hL P.depth).toDomSeq.mem_iff x _).1 (DomainSeq.mem_toDomSeq_Ω _ |>.2 ?_)
    have h := DomainSeq.localisedSeq_Ω_subset _ ((DomainSeq.mem_toDomSeq_Ω _).1
      (((hX.stageLocalSeq hL 𝔫 l).toDomSeq.mem_iff x _).2 le_rfl))
    rw [stageSeq_Ω] at h ⊢
    rw [stageΩ_depth hX.isActive.depth_lt.le]
    unfold stageΩ at h
    split_ifs at h
    · exact h
    · exact hX.Ω_subset_reducedΩ _ h
  refine (congrArg v (DomainSeq.bc_toDomSeq_eq_centre_cubeOf _ x)).trans ?_
  conv_lhs => rw [← hv]
  exact (DomainSeq.cellGauge_centre_cubeOf v hsc _).trans (congrFun hv x)

include hX in
variable (hX hL) in
omit [CompactSpace G.carrier] in
/-- **A function which is constant on the blocks of the last sequence and trivial off `X`** is
constant on the blocks of the points of `T^{(n)}` off `X \ Ω_n`, which is what the covariance of the
problems of the stages asks of a gauge transformation (`stageReferenceField_gauge`). -/
theorem apply_centre_cubeOf_eq_of_cellGauge_eq {v : Site C.size → G.carrier}
    (hv : (hX.stageSeq hL P.depth).cellGauge v = v)
    (hvX : ∀ x ∉ (C.pi n ℓ.ord_le).unionSites X, v x = 1) :
    ∀ x ∉ (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n,
      v ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) = v x := fun x hx ↦ by
  by_cases hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X
  · have hxΩ : x ∈ ℓ.Ω n := by_contra fun h ↦ hx (mem_sdiff.2 ⟨hxX, h⟩)
    have hsc : n ≤ (hX.stageSeq hL P.depth).toDomSeq.sc x :=
      ((hX.stageSeq hL P.depth).toDomSeq.mem_iff x n).1 <| (DomainSeq.mem_toDomSeq_Ω _).2 <| by
        rw [stageSeq_Ω, stageΩ_depth hX.isActive.depth_lt.le]
        exact hX.Ω_subset_reducedΩ n hxΩ
    rw [← hv]
    exact DomainSeq.cellGauge_centre_cubeOf v hsc _
  · rw [hvX x hxX]
    exact hvX _ (mt (((CubeGrid.isUnion_unionSites X).of_dvd
      (C.cells_side_dvd_pi ℓ.ord_le)).mem_iff_centre x).2 hxX)

/-- **The coordinates of a stage are covariant** (Core, `lem:average`(iii); the proof of
`lem:stage-invariance`(iii)): let the data `V^{(m+1)}` be regular, and let `v` be a gauge
transformation of the fine lattice which is constant on the blocks of the last sequence and trivial
off `X`.  If `B` are coordinates of `V^{(m)}_j`, then `Ad_vB` are coordinates of `(V^v)^{(m)}_j`:
the reference field transforms by the values of `v` at the points of `T^{(j)}`, as the field does.
-/
theorem IsStageCoordinate.gauge [NeZero N] {B : ℓ.StageCoordinates P.toOperationParams X
      𝔫.cubeTest.hG} {B₃ : ℝ}
    (H : (hX.stageLocalSeq hL 𝔫 (m + 1)).MinimiserUniquenessHyp 𝔫.cubeTest.hr
      ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)
    (h : hX.IsStageCoordinate hL 𝔫 m hm V (B m hm))
    (hreg : hX.IsStageRegular hL 𝔫 (m + 1)
      (ℓ.stageNext P.toOperationParams X 𝔫.cubeTest.hr (P.oldOrder n + m) hm V))
    {v : Site C.size → G.carrier} (hv : (hX.stageSeq hL P.depth).cellGauge v = v)
    (hvX : ∀ x ∉ (C.pi n ℓ.ord_le).unionSites X, v x = 1) :
    hX.IsStageCoordinate hL 𝔫 m hm (V.gauge v) (B.gauge v m hm) := by
  rw [IsStageCoordinate, stageReferenceField_gauge H hm
      (hX.apply_centre_cubeOf_eq_of_cellGauge_eq hL hv hvX) hreg,
    hX.cellGauge_stageLocalSeq_eq hL 𝔫 hv, GField.cast_gauge_eq,
    Data.gauge_apply_of_le _ _ (hm.trans_le ℓ.ord_le).le, GField.cast_gauge_eq]
  funext b
  refine (fluctCoord_gauge _ (fun y ↦ v ((C.cells (P.oldOrder n + m)
    (hm.trans_le ℓ.ord_le).le).centre (y.cast (ℓ.cellNum_eq_of_lt hm).symm))) (B m hm) b).trans ?_
  rw [congrFun h b]
  rfl

/-- **The data of all stages are regular if those of the label in some gauge are** (Core, the proof
of `lem:operation-tests`, "From `m + 1` to `m`").  Let `B` be coordinates of the fields of the
stages at the data `V` of the label, and let `v` be a gauge transformation which is constant on the
blocks of the last sequence and trivial off `X`.  Let the data `𝖵^{(m)}_X` formed with `Ad_vB` and
initial data `W`, which agree with those of `U^{(N)}_{n,X}` at `V^v`, be regular with `a ≤ a₁` for
all `m`.  Then the data of `U^{(m)}_{n,X}` at `V` are regular with `a` for all `m`.

The coordinates of the stage `m` can be transformed only where the data of the stage `m + 1` are
regular, so that this is an induction from `m = N` down. -/
theorem isRegularData_stageLocalData_of_realLabelData [NeZero N] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) {W : Data G C.toScales} {a : ℝ}
    (ha : a ≤ 𝔫.cubeTest.a₁v) {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG}
    (hB : ∀ m hm, hX.IsStageCoordinate hL 𝔫 m hm
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) (B m hm))
    {v : Site C.size → G.carrier} (hv : (hX.stageSeq hL P.depth).cellGauge v = v)
    (hvX : ∀ x ∉ (C.pi n ℓ.ord_le).unionSites X, v x = 1)
    (hW : W.EqOnLayers (hX.stageLocalSeq hL 𝔫 P.depth) ((C.pi n ℓ.ord_le).unionSites X)
      (hX.stageLocalData hL 𝔫 P.depth
        (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) P.depth)))
    (hreg : ∀ m, P.oldOrder n + m ≤ n →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
        (hX.realLabelData hL 𝔫 W (B.gauge v) m) a) {m : ℕ} (hm : P.oldOrder n + m ≤ n) :
    IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
      (hX.stageLocalData hL 𝔫 m (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)) a := by
  have H := hS.minimiserHyp_stageLocalSeq hX hL
  -- where the data `𝖵^{(m)}_X` are those of the stage at `V^v`
  have key (m : ℕ) (hm : P.oldOrder n + m ≤ n)
      (h : (hX.realLabelData hL 𝔫 W (B.gauge v) m).EqOnLayers (hX.stageLocalSeq hL 𝔫 m)
        ((C.pi n ℓ.ord_le).unionSites X) (hX.stageLocalData hL 𝔫 m
          (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) m))) :
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
        (hX.stageLocalData hL 𝔫 m (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m)) a := by
    have h' := (h.isRegularData_iff (H m).two_mul_L_le (H m).hasCollar).1 (hreg m hm)
    rw [stageData_gauge] at h'
    exact (hX.isRegularData_stageLocalData_gauge_iff hL 𝔫 (H m).two_mul_L_le m
      (hX.apply_centre_cubeOf_eq_of_cellGauge_eq hL hv hvX) _ _).1 h'
  refine key m hm (eqOnLayers_realLabelData_of_isStageCoordinate hS (fun m hm h ↦ ?_)
    (fun m hm ↦ ?_) hm)
  · rw [stageData_gauge]
    refine (hB m hm).gauge (H (m + 1)).toMinimiserUniquenessHyp ?_ hv hvX
    rw [← stageData_succ hm]
    exact (key (m + 1) hm h).mono ha
  · obtain rfl : m = P.depth := by
      have := hX.isActive.depth_lt
      unfold OperationParams.oldOrder at hm
      omega
    exact hW

end Label.IsSmallOld

end CoreLean.WilsonLoop
