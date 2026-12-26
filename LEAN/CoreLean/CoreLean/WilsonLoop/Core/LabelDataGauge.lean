module

public import CoreLean.WilsonLoop.Core.LabelDataNewBackground
public import CoreLean.WilsonLoop.Core.OperationGauge

/-!
# The gauge of the box, as a gauge of the field of the label

`Core/LabelDataNewBackground.lean` proves `lem:label-data-background` of the Core for fields whose
data `V^{(N)}` of the last stage are in the gauge of `def:box-fluctuation`(iv), `V^{(N)} = V_0` on
the tree `T^r_0`.  This file shows that every field `V` of the label can be brought into this gauge
by a gauge transformation `v` of the fine lattice which does not change the factor `Π^Θ_X` of the
operation, and so removes the hypothesis on the gauge.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_cellGauge_boxTree`: the transformation `v`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.operationGaugeProduct_gauge_of_cellGauge_eq`: `Π^Θ_X` is
  invariant under the transformations which are constant on the blocks of `𝐁^{(N)}`.
* `MinimiserConstants.IsStageFieldConstant.exists_gauge_labelData_newBackground` (in
  `CoreLean.WilsonLoop`): the lemma for `V^v`, without a hypothesis on the gauge.

## Implementation notes

* **The transformation `v` on the fine lattice.**  The transformation `u` of
  `def:box-fluctuation`(iv) acts on the data `V^{(N)}` at the points of the layers in
  `P_0 \ P_{N+1}`, and is trivial at the other points.  As a transformation of `T^{(0)}` it is
  not constant on the blocks of these points, as the invariance of the gauge fixings `𝗀_j` of the
  stages requires.  So `v` has on each block of the determining partition of `𝐁^{(N)}` the value of
  `u` at the centre of the block (`DomainSeq.cellGauge`).  It is constant on these blocks, and
  "trivial off the points of the layers" becomes "trivial off `Λ_X` and on `W_h^{∼1}`", which are
  unions of blocks.  At the ends of the bonds of the layers of `𝐁^{(N)}` it is `u`.
* **The stages.**  On `D_j` the blocks of `𝐁^{(N)}` have a scale of at least `j + 1`, so `v` has the
  same value at the points of `T^{(j)}` in a block of `T^{(j+1)}`; this is what `𝗀_j ψ_j` needs
  (`stageWeight_gauge`).  No composition with the transformations of the groups
  `𝒢_j` is needed.

## References

* Core, `lem:label-data-background`, `def:box-fluctuation`(iv) and the remark after it,
  `lem:stage-invariance`, `def:r-operation`(i), `def:chain-members`(iii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

/-- **`w'' = w'`**: the function `cellGauge w` is constant on the blocks. -/
@[simp]
theorem cellGauge_cellGauge {α : Type*} (w : Site S.size → α) :
    D.cellGauge (D.cellGauge w) = D.cellGauge w := by
  funext x
  refine (congrArg (D.cellGauge w) (D.bc_toDomSeq_eq_centre_cubeOf x)).trans ?_
  exact cellGauge_centre_cubeOf w le_rfl _

end DomainSeq

namespace Label.IsSmallOld

variable {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

section Tree

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
  (hL : 28 ≤ C.L)

/-- **A gauge transformation into the gauge of `def:box-fluctuation`(iv) which is constant on the
blocks of `𝐁^{(N)}`** (Core, the remark after `def:box-fluctuation`): for reference data `W₀` and
data `W = V^{(N)}` there is a gauge transformation `v` of the fine lattice, constant on the blocks
of the last sequence and trivial off `Λ_X` and on `W_h^{∼1}`, with `W^v = W₀` on the tree `T^r_0`.

The Core's transformation is trivial off the points of the layers in `P_0 \ P_{N+1}`
(`existsUnique_isBoxTreeGauge`).  On the fine lattice such a transformation is not constant on the
blocks of these points.  `v` has on each block the value of the Core's transformation at its centre;
the two agree at the ends of the bonds of the layers. -/
theorem exists_cellGauge_boxTree (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales) :
    ∃ v : Site C.size → G.carrier, (hX.stageSeq hL P.depth).cellGauge v = v ∧
      (∀ x ∉ ℓ.treatedBox P X, v x = 1) ∧ (∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 1, v x = 1) ∧
      ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P X R i hi, W.gauge v i b.1 b.2 = W₀ i b.1 b.2 := by
  obtain ⟨u, ⟨hu, hu'⟩, -⟩ := hX.existsUnique_isBoxTreeGauge hL R W₀ W
  have hN := hX.isActive.depth_lt.le
  have hhn := hX.isActive.oldOrder_lt_baseOrder
  have hbn := hX.isActive.baseOrder_add_one_lt
  -- the value of `v` at a point of a union of cells of the scale `m`, of a smaller block
  have hconst {Y : Finset (Site C.size)} {m : ℕ} (hm : m ≤ C.k) (hY : (C.cells m hm).IsUnion Y)
      {x : Site C.size} (hx : (hX.stageSeq hL P.depth).toDomSeq.sc x ≤ m) :
      x ∈ Y ↔ SmallFieldBlocks.bc (hX.stageSeq hL P.depth).toDomSeq x ∈ Y := by
    rw [(hX.stageSeq hL P.depth).bc_toDomSeq_eq_centre_cubeOf x]
    exact (hY.of_dvd (Scales.cells_side_dvd_cells _ hm hx)).mem_iff_centre x
  have hout {x : Site C.size} (hx : x ∉ ℓ.treatedBox P X ∨ x ∈ ℓ.oldNbhd X (P.oldOrder n) 1) :
      u x = 1 := hu x fun h ↦ by
    obtain ⟨i, hi, hhi, hin, y, hy, rfl⟩ := mem_boxVertices.1 h
    obtain ⟨hy₁, hy₂⟩ := mem_sdiff.1 hy
    rw [mem_boxPoints] at hy₁ hy₂
    refine hx.elim
      (fun hx ↦ hx (boxShell_zero ℓ P X ▸ hX.boxShell_subset_of_le (Nat.zero_le _) hy₁))
      fun hx ↦ hy₂ (hX.boxShell_subset_of_le (q' := P.depth + 1) ?_ ?_)
    · unfold OperationParams.oldOrder at hhi; omega
    · rwa [boxShell_of_depth_lt ℓ X (Nat.lt_succ_self _)]
  refine ⟨(hX.stageSeq hL P.depth).cellGauge u, DomainSeq.cellGauge_cellGauge _ u, fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun i hi b hb ↦ ?_⟩
  · refine hout (.inl (mt (hconst ℓ.ord_le (hX.isUnion_treatedBox.of_dvd
      (C.cells_side_dvd_pi ℓ.ord_le)) ?_).2 hx))
    exact DomainSeq.sc_le_of_notMem (by simp [stageΩ_depth hN, reducedΩ_of_gt])
  · refine hout (.inr ((hconst (by have := ℓ.ord_le; omega)
      ((isUnion_oldNbhd (by omega) 1).of_dvd (C.cells_side_dvd_r _)) ?_).1 hx))
    refine (DomainSeq.sc_le_of_notMem (i := P.oldOrder n) ?_).trans (Nat.le_succ _)
    rw [stageSeq_Ω, stageΩ_depth hN]
    exact fun h ↦ (mem_reducedΩ_iff_of_mem_unionSites (Nat.lt_succ_self _)
      (hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num) hx)).1 h
        (hX.oldNbhd_one_subset_reducedRegion_succ le_rfl hhn.le hx)
  · have hbl := (DomainSeq.mem_layerBonds _).1 (hX.boxTree_subset_layerBonds hL R i hi hb)
    rw [← hu' i hi b hb, Data.gauge_apply_of_le _ _ hi, Data.gauge_apply_of_le _ _ hi]
    exact congrArg₂ (fun g g' ↦ g * W i b.1 b.2 * g'⁻¹)
      (DomainSeq.cellGauge_centre_of_notMem u hi hbl.2.1)
      (DomainSeq.cellGauge_centre_of_notMem u hi hbl.2.2)

end Tree

variable [CompactSpace G.carrier] [NeZero N] {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  {𝔫 : StageNumbers C G} {ρ : ℝ} {L : ℕ} {K : MinimiserConstants G ρ L} {hr : G.IsLogRadius ρ}
  {hG : G.LieInput} {eMc : ℕ} (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc)
  {A A' : (j : ℕ) → Form1 N (C.cellNum j)}
include hS

/-- **`Π^Θ_X` is invariant under the gauge transformations which are constant on the blocks of
`𝐁^{(N)}`** (Core, `lem:stage-invariance`(iii), `def:r-operation`(i)), the outer variables being
replaced by any others of the same norms, such as their transforms by the adjoint action.
`operationGaugeProduct_gauge` asks that `v` is constant on the cells in `X` of all scales up to `n`,
which the transformation of `exists_cellGauge_boxTree` is not. -/
theorem operationGaugeProduct_gauge_of_cellGauge_eq {v : Site C.size → G.carrier}
    (hv : (hX.stageSeq hL P.depth).cellGauge v = v) (hA : ∀ j μ y, ‖A' j μ y‖ = ‖A j μ y‖)
    (R : SignedPerm (Fin 4)) (s : ℝ) (V : Data G C.toScales) :
    hX.operationGaugeProduct hL 𝔫 R s (V.gauge v) A' =
      hX.operationGaugeProduct hL 𝔫 R s V A := by
  have hsc {i : ℕ} {x : Site C.size} (hx : x ∈ ℓ.reducedΩ P.toOperationParams X i) (hin : i ≤ n) :
      i ≤ (hX.stageSeq hL P.depth).toDomSeq.sc x :=
    ((hX.stageSeq hL P.depth).toDomSeq.mem_iff x i).1 <| (DomainSeq.mem_toDomSeq_Ω _).2 <| by
      rwa [stageSeq_Ω, stageΩ_depth hX.isActive.depth_lt.le]
  have hcell {i m : ℕ} {x : Site C.size} (hx : x ∈ ℓ.reducedΩ P.toOperationParams X i)
      (hin : i ≤ n) (hm : m ≤ i) (hmk : m ≤ C.k) :
      v ((C.cells m hmk).centre ((C.cells m hmk).cubeOf x)) = v x := by
    rw [← hv]
    exact DomainSeq.cellGauge_centre_cubeOf v (hm.trans (hsc hx hin)) hmk
  have hwn : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∈ ℓ.Ω n →
      v ((C.cells n ℓ.ord_le).centre ((C.cells n ℓ.ord_le).cubeOf x)) = v x :=
    fun x _ hx ↦ hcell (hX.Ω_subset_reducedΩ n hx) le_rfl le_rfl _
  refine hX.operationProduct_gauge hL hS hwn (fun m hm W B ↦ ?_)
    (hX.dependsOnNorms_stageWeight hL 𝔫) hA R s V
  refine stageWeight_gauge (hS.stagesMinimal hX hL (m + 1)) hm hwn (fun x hx ↦ ?_) W B
  have hx' := (mem_sdiff.1 (mem_inter.1 hx).2).1
  exact (hcell hx' hm le_rfl _).trans (hcell hx' hm (Nat.le_succ _) _).symm

end Label.IsSmallOld

namespace MinimiserConstants.IsStageFieldConstant

open Label Label.IsSmallOld

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ}
  (hc : K.IsStageFieldConstant hr hG c) {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}
  (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports) (hκ : 0 < 𝔫.κs)
  (hκ' : 𝔫.κs ≤ 1 / 4) {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  {R : SignedPerm (Fin 4)} {s : ℝ} {z : BoxPairCentre C n G} {B₃ : ℝ}

include hc hS h𝔱 hκ hκ' in
/-- **The data of the label at the new background, in the gauge of the box** (Core,
`lem:label-data-background`, `def:box-fluctuation`(iv)).  Let `V` be a field of the label with
`Π^Θ_X ≠ 0`, and let the outer field of the centre `z` of the box be `V^{(N)}` on the bonds of
`T^{(n)}` in `X` with no end in `Λ_X`.  There is a gauge transformation `v`, constant on the blocks
of `𝐁^{(N)}` and trivial off `Λ_X` and on `W_h^{∼1}`, which does not change `Π^Θ_X`, such that `V^v`
has its data `V^{(N)}` in the gauge of `def:box-fluctuation`(iv), and the conclusion of
`exists_labelData_newBackground` holds for the fields `V^v` and `F^v`.

* **The field `F`** is transformed with `V`: `v` is trivial at the points of `W_h^{∼1}`, but a bond
  with one end there can have its other end at a point which `v` moves.
* **The new background sees `v`** at the bonds of `T^{(n)}` with an end in `Λ_X`, where its data are
  `V_n` (`def:chain-members`(iii)).  The averages `M^n(U_n)` on the bonds with no end in `Λ_X`,
  which alone enter here, are the same for `V` and `V^v`.  So the statement is for every `Vn` with
  these averages, that is, for `U_n` formed with `V` or with `V^v`.  That the second is the
  transform of the first by the values of `v` on `T^{(n)}` is not proved here. -/
theorem exists_gauge_labelData_newBackground (hP : 2 * P.aStar ≤ c)
    (hδ : ∀ j, P.oldOrder n ≤ j → j < n → P.δ' j ≤ c)
    (H : ℓ.IsBoxPairCentreAt P X 𝔫 R s z B₃)
    (hGz : 𝔫.cubeTest.IsMoveGaugeReal n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) z)
    (V : Data G C.toScales) (A : (j : ℕ) → Form1 N (C.cellNum j))
    (hz : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
        z.outer b.1 b.2 = ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2)
    (hΘ : hX.operationGaugeProduct hL 𝔫 R s V A ≠ 0) :
    ∃ v : Site C.size → G.carrier, (hX.stageSeq hL P.depth).cellGauge v = v ∧
      (∀ x ∉ ℓ.treatedBox P.toOperationParams X, v x = 1) ∧
      (∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 1, v x = 1) ∧
      (∀ A' : (j : ℕ) → Form1 N (C.cellNum j), (∀ j μ y, ‖A' j μ y‖ = ‖A j μ y‖) →
        hX.operationGaugeProduct hL 𝔫 R s (V.gauge v) A' =
          hX.operationGaugeProduct hL 𝔫 R s V A) ∧
      ∀ (Vn : Config N (C.cellNum n)) (F : Data G C.toScales),
        (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X),
            Vn b.1 b.2 = ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2) →
        (∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
          b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) →
            F i b.1 b.2 = V i b.1 b.2) →
        (∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi,
          ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) P.depth i b.1 b.2 =
            ℓ.boxPairReferenceAt P X 𝔫 R s z Vn i b.1 b.2) ∧
        ∃ W : Data G C.toScales,
          W.toComplex = hX.lastStageData hL 𝔫 Vn (ℓ.boxPairReferenceAt P X 𝔫 R s z Vn)
            ((ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr
              (V.gauge v) P.depth).toComplex.bondRows (ℓ.boxPairReferenceAt P X 𝔫 R s z Vn))
            (F.gauge v).toComplex ∧
          (∀ m, P.oldOrder n + m ≤ n →
            (hX.realLabelData hL 𝔫 W (hX.labelCoordinates hL 𝔫 (V.gauge v)) m).EqOnLayers
                (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
                (hX.stageLocalData hL 𝔫 m
                  (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) m)) ∧
              hX.realLabelConfig hL 𝔫 W (hX.labelCoordinates hL 𝔫 (V.gauge v)) m =
                hX.stageMinimiser hL 𝔫 m
                  (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) m)) ∧
          ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
            b ∈ C.bondsWithin i hi (ℓ.componentInterior X) →
              hX.realLabelData hL 𝔫 W (hX.labelCoordinates hL 𝔫 (V.gauge v)) 0 i b.1 b.2 =
                V.gauge v i b.1 b.2 := by
  obtain ⟨u, -, -, hu⟩ := hX.exists_boxPairReference_eq_averages hL H fun x _ ↦ hGz x
  obtain ⟨v, hv, hvΛ, hvW, hvT⟩ := hX.exists_cellGauge_boxTree hL R (Data.averages 𝔫.cubeTest.hr
    (((ℓ.boxMinimiserAt P X 𝔫 R s z.outer).extend 1).gauge u))
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth)
  have hΘv (A' : (j : ℕ) → Form1 N (C.cellNum j)) (hA : ∀ j μ y, ‖A' j μ y‖ = ‖A j μ y‖) :
      hX.operationGaugeProduct hL 𝔫 R s (V.gauge v) A' = hX.operationGaugeProduct hL 𝔫 R s V A :=
    hX.operationGaugeProduct_gauge_of_cellGauge_eq hL hS hv hA R s V
  -- the data are not changed on the bonds of `T^{(n)}` with no end in `Λ_X`
  have hout : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
      ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) P.depth n b.1 b.2 =
        ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2 := fun b hb ↦ by
    have hb' := not_or.1 (mt Scales.mem_bondsMeeting.2 (mem_sdiff.1 hb).2)
    rw [stageData_gauge, Data.gauge_apply_of_le _ _ ℓ.ord_le]
    exact (congrArg₂ (fun g g' ↦ g * _ * g'⁻¹) (hvΛ _ hb'.1) (hvΛ _ hb'.2)).trans (by simp)
  refine ⟨v, hv, hvΛ, hvW, hΘv, fun Vn F hVn hF ↦ ?_⟩
  have hT : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi,
      ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) P.depth i b.1 b.2 =
        ℓ.boxPairReferenceAt P X 𝔫 R s z Vn i b.1 b.2 := fun i hi b hb ↦ by
    rw [stageData_gauge, hvT i hi b hb, ← hu i hi b (.inl hb)]
    exact hX.boxPairReferenceAt_apply_congr hL
      (fun c hc ↦ (congrArg _ (hz c hc)).trans (hVn c hc).symm) (.inl hb)
  exact ⟨hT, hc.exists_labelData_newBackground hS h𝔱 hκ hκ' hX hL hP hδ H hGz (V.gauge v)
    (F.gauge v) A (fun b hb ↦ (hz b hb).trans (hout b hb).symm)
    (fun b hb ↦ (hVn b hb).trans (congrArg _ (hout b hb).symm))
    (fun i hi b hb hbW ↦ by
      rw [Data.gauge_apply_of_le _ _ hi, Data.gauge_apply_of_le _ _ hi]
      simp only [GField.gauge, hF i hi b hb hbW])
    ((hΘv A fun _ _ _ ↦ rfl).trans_ne hΘ) hT⟩

end MinimiserConstants.IsStageFieldConstant

end CoreLean.WilsonLoop
