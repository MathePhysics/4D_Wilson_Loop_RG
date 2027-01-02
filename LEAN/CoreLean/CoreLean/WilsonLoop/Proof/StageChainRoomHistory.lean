module

public import CoreLean.WilsonLoop.Core.ComponentNearData
public import CoreLean.WilsonLoop.Core.StageChainEnds
public import CoreLean.WilsonLoop.Core.StageComponentIntegralSlab
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.PiFactorRestNull
public import CoreLean.WilsonLoop.Proof.ComponentNearOneRun
public import CoreLean.WilsonLoop.Proof.RunLocalHaarBlocks
public import CoreLean.WilsonLoop.Proof.StageChainRoomZero
public import CoreLean.WilsonLoop.Proof.StageRoomNumbers

/-!
# The stages of the operation have room along a history — `thm:r-operation`(i), (v)

Let `X` be a small and old component of a term of `F_{n+1} T ϱ^h_n` on which the operation `𝐑` acts.
At every field off the box of `X` which extends to a field `V` with `χ_{n+1}(X)(V) ≠ 0`, the rests
of a Haar block of the old fields of `X` at which every stage holds with room at some point of the
top level are not null.

The proof.  The last stage has room at some data `W` which are `V` off the box and the old data on
the bonds which no stage writes, if the old data are near `1`
(`IsStageRoomNumbers.exists_forall_hasStageRoomAt_depth`).  Take the point `x` of the top level with
the fields of `W` and the coordinates `B_j = 0`.  The data of the label overwritten by `x` are `W`
on the bonds which the last stage reads: on the variables of the chain by the choice of `x`, on the
old bonds as `W` are the old data, and on the bonds of the order `n + 1` with an end in `Ω_{n+1}` as
both are `V`.  So the last stage has room there, and every stage has
(`Label.IsSmallOld.isStageChainRoom_of_coord_eq_zero`).  The old fields near `1` are not a null set
(`chargesNearOne_historyForm`), so neither is the set of their rests.

A relic region of the order `m` has old fields which fail the test of the order `m`, so the old
fields are near `1` off the old region `Z_h` only.  The relic regions which meet `X` lie in `Z_h`
(`relic_subset_Z_oldOrder`).

## Main statements

* `Label.IsSmallOld.eqOn_overwrite_stageLocalReadBonds`: the data of the label overwritten by a
  point of the top level, on the bonds which the last stage reads.
* `MinimiserConstants.IsStageNumbers.exists_isStageChainRoom_of_hasStageRoomAt`: a point of the top
  level with the field `V` on the slab at which every stage has room, from data at which the last
  stage has room.
* `DensityTerm.ComponentForm.HaarBlock.exists_measurableSet_restMeasure_ne_zero`: a property which
  holds at all old fields near `1`, whatever the field near `X`, holds at rests which are not null.
* `ParameterConstants.TubeSetting.exists_isStageChainRoom_historyDensity`: the stages have room
  along a history.

## References

* Core, `thm:r-operation`(i), (v), `lem:stage-coordinates`, `def:successive-sequences`,
  `prop:last-tests`, `prop:preparatory-tests`, `def:density`(iv), `def:treated-components`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}

/-! ### The data which the last stage reads -/

namespace Label.IsSmallOld

variable {j : ℕ} {ℓ : Label C (j + 1)} {P : ROperationParams}
  {X : Finset (C.pi (j + 1) ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X)
  (hL : 28 ≤ C.L)

/-- **The bonds of the order `n` in `X` of the last sequence are variables of the chain or have an
end in `Ω_n`** (Core, `def:successive-sequences`(ii)), `n = j + 1`: a bond of the layer `n` of the
sequence of the last stage with no end in `Ω_n` has an end in `D_{n-1}`, so it is one of the
averages `𝖼(D_{n-1})`, all of which are variables of the top level. -/
theorem inl_mem_stageChainIndex_of_mem_layerBonds {b : Fin 4 × Site (C.cellNum (j + 1))}
    (hb : b ∈ (hX.stageSeq hL P.depth).layerBonds (j + 1) ℓ.ord_le)
    (hbX : b ∈ C.bondsWithin (j + 1) ℓ.ord_le ((C.pi (j + 1) ℓ.ord_le).unionSites X))
    (hbΩ : b ∉ C.bondsMeeting (j + 1) ℓ.ord_le (ℓ.Ω (j + 1))) :
    .inl ⟨j + 1, b⟩ ∈ ℓ.stageChainIndex P.toOperationParams X (j + 1) := by
  rw [DomainSeq.layerBonds_eq_sdiff, mem_sdiff, stageSeq_Ω, stageΩ_depth hX.isActive.depth_lt.le]
    at hb
  rw [inl_mk_mem_stageChainIndex, stageChainBonds_self_succ,
    dite_eq_left ⟨Nat.lt_succ_iff.1 hX.oldOrder_lt, j.lt_succ_self⟩, stageFreeCoarseBonds_last,
    mem_stageCoarseBonds]
  obtain ⟨hX₁, hX₂⟩ := Scales.mem_bondsWithin.1 hbX
  obtain ⟨hΩ₁, hΩ₂⟩ := not_or.1 (mt Scales.mem_bondsMeeting.2 hbΩ)
  exact ⟨Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 hb.1).imp
    (fun h ↦ mem_inter.2 ⟨hX₁, mem_sdiff.2 ⟨h, hΩ₁⟩⟩)
    fun h ↦ mem_inter.2 ⟨hX₂, mem_sdiff.2 ⟨h, hΩ₂⟩⟩), hbΩ⟩

/-- **The data `V₀` overwritten by a point of the top level are the data `W` on the bonds which the
last stage reads** (Core, `def:successive-sequences`(ii), (iii)), if the fields of the point are
those of `W`, and `W` are `V₀` on the old bonds of `X` which no stage writes and on the Haar
distributed bonds near `X`.  The relic regions are isolated, so that the bonds of the order `n`
which meet `X` and `Ω_n` are Haar distributed. -/
theorem eqOn_overwrite_stageLocalReadBonds (hℓ : ℓ.IsolatedRelics) {hG : G.LieInput}
    {V₀ W : Data G C.toScales}
    (x : ℓ.stageChainSpace P.toOperationParams X hG
      (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))))
    (hx : ∀ b (hb : .inl b ∈ ℓ.stageChainIndex P.toOperationParams X
      (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1)))), x ⟨.inl b, hb⟩ = W.toBond b)
    (hold : ∀ i (_ : i ≤ C.k), ∀ b : Fin 4 × Site (C.cellNum i),
      (⟨i, b⟩ : C.toScales.Bond) ∈ ℓ.dataBonds X →
      .inl ⟨i, b⟩ ∉ ℓ.stageChainIndex P.toOperationParams X (j + 1) → i < j + 1 →
        W i b.1 b.2 = V₀ i b.1 b.2)
    (hnear : ∀ b ∈ ℓ.nearHaarBonds P X, W (j + 1) b.1 b.2 = V₀ (j + 1) b.1 b.2) :
    Set.EqOn (V₀.overwrite _ x).toBond W.toBond (hX.stageLocalReadBonds hL P.depth) := by
  rintro ⟨i, b⟩ hb
  by_cases hc : .inl ⟨i, b⟩ ∈ ℓ.stageChainIndex P.toOperationParams X
      (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1)))
  · rw [Data.toBond_overwrite_of_mem _ _ hc, hx]
  rw [Data.toBond_overwrite_of_notMem _ _ hc]
  rw [Nat.add_sub_cancel' hX.oldOrder_lt.le] at hc
  have hbD := hX.stageLocalReadBonds_subset_dataBonds hL P.depth hb
  obtain ⟨hi, hin, hbX⟩ :=
    Scales.mem_bondsUpTo_iff_mem_bondsWithin.1 (Label.dataBonds_subset_bondsUpTo hbD)
  rcases hin.lt_or_eq with hin | rfl
  · exact (hold i hi b hbD hc hin).symm
  refine (hnear b ?_).symm
  have hbΩ : b ∈ C.bondsMeeting (j + 1) ℓ.ord_le (ℓ.Ω (j + 1)) := by
    by_contra hbΩ
    rcases hb with ⟨⟨_, hbl⟩, -⟩ | ⟨hbX, -⟩
    · exact hc (hX.inl_mem_stageChainIndex_of_mem_layerBonds hL hbl hbX hbΩ)
    · obtain ⟨_, _, hbΩ'⟩ := Scales.mem_bondsUpTo_iff_mem_bondsWithin.1 hbX
      exact hbΩ (Scales.bondsMeeting_mono inter_subset_right
        (Scales.bondsWithin_subset_bondsMeeting _ hbΩ'))
  have hbr : b ∈ ℓ.regionBonds X := Scales.bondsWithin_subset_bondsMeeting _ hbX
  rw [hX.nearHaarBonds_eq]
  exact mem_inter.2 ⟨hbr, (Label.mem_haarBonds ℓ).2
    ⟨hbΩ, hX.notMem_relicBonds_of_mem_regionBonds hℓ hbr⟩⟩

end Label.IsSmallOld

/-! ### A point of the top level at which every stage has room -/

namespace MinimiserConstants.IsStageNumbers

open Label Label.IsSmallOld

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {c ε₁ : ℝ} {𝔫 : StageNumbers C G} {j : ℕ}
  {ℓ : Label C (j + 1)} {P : ROperationParams} {X : Finset (C.pi (j + 1) ℓ.ord_le).Idx}

/-- **Every stage has room at a point of the top level over the field `V` on the slab** (Core,
`lem:stage-coordinates`, `prop:last-tests`), `n = j + 1`, if the last stage has room at data `W`
which are the field `V` of the order `n` off the box, and the data `V₀` on the old bonds of `X`
which no stage writes, and if `V₀` is `V` on the Haar distributed bonds near `X`.  The point has the
fields of `W` and the coordinates zero. -/
theorem exists_isStageChainRoom_of_hasStageRoomAt (hN : K.IsStageNumbers hr hG eMc c 𝔫 P (j + 1))
    (hc : K.IsStageConstant hr hG c) (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
    (hℓ : ℓ.IsolatedRelics) (ha : 2 * P.aStar ≤ K.a₁v) (hε₁ : ε₁ < 2 * P.aStar)
    (hstep : hX.PassesStageRoom hL 𝔫 ε₁)
    {V₀ W : Data G C.toScales} {V : GField G (C.cellNum (j + 1))}
    (hV₀ : ∀ b ∈ ℓ.nearHaarBonds P X, V₀ (j + 1) b.1 b.2 = V b.1 b.2)
    (hV : ∀ b ∈ ℓ.offBoxBonds P X, W (j + 1) b.1 b.2 = V b.1 b.2)
    (hold : ∀ i (_ : i ≤ C.k), ∀ b : Fin 4 × Site (C.cellNum i),
      (⟨i, b⟩ : C.toScales.Bond) ∈ ℓ.dataBonds X →
      .inl ⟨i, b⟩ ∉ ℓ.stageChainIndex P.toOperationParams X (j + 1) → i < j + 1 →
        W i b.1 b.2 = V₀ i b.1 b.2)
    (hW : hX.HasStageRoomAt hL 𝔫 P.depth ε₁ W) :
    ∃ o, hX.IsStageChainRoom hL 𝔫 V₀ ((hX.stageSlabEquiv 𝔫.cubeTest.hG hℓ).symm
      ((ℓ.offBoxEquiv P X G (GField.restrict (ℓ.offBoxBonds P X) V)).1, o)) := by
  -- the point with the fields of `W` and the coordinates zero
  obtain ⟨x, hx, hx₀⟩ : ∃ x : ℓ.stageChainSpace P.toOperationParams X 𝔫.cubeTest.hG
      (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))),
      (∀ b hb, x ⟨.inl b, hb⟩ = W.toBond b) ∧
        ∀ b hb, x ⟨.inr b, hb⟩ = (0 : LieSpace 𝔫.cubeTest.hG) :=
    ⟨fun | ⟨.inl b, _⟩ => W.toBond b | ⟨.inr _, _⟩ => (0 : LieSpace 𝔫.cubeTest.hG),
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have htop : hX.HasStageRoomAt hL 𝔫 P.depth ε₁ (V₀.overwrite _ x) :=
    (hasStageRoomAt_congr_of_eqOn (hX.eqOn_overwrite_stageLocalReadBonds hL hℓ x hx hold
      fun b hb ↦ (hV b (mem_nearHaarBonds.1 hb).1).trans (hV₀ b hb).symm)).2 hW
  have hdepth : j + 1 - P.oldOrder (j + 1) = P.depth := by
    have := hX.isActive.depth_lt
    rw [OperationParams.oldOrder]
    omega
  have hroom := hX.isStageChainRoom_of_coord_eq_zero hL hN hc ha hε₁ hstep V₀ x hx₀
    (by convert htop using 1)
  -- its field on the slab is `V`
  refine ⟨(hX.stageSlabEquiv 𝔫.cubeTest.hG hℓ x).2, ?_⟩
  rwa [show (ℓ.offBoxEquiv P X G (GField.restrict (ℓ.offBoxBonds P X) V)).1 =
    (hX.stageSlabEquiv 𝔫.cubeTest.hG hℓ x).1 from funext fun b ↦ ?_, Prod.mk.eta,
    MeasurableEquiv.symm_apply_apply]
  have hbi : .inl ⟨j + 1, b.1⟩ ∈ ℓ.stageChainIndex P.toOperationParams X
      (P.oldOrder (j + 1) + (j + 1 - P.oldOrder (j + 1))) :=
    hX.slabIndex_subset_stageChainIndex hℓ (mem_map_of_mem _ (mem_map_of_mem (C.bondMk _) b.2))
  have h := hX.stageSlabEquiv_symm_apply_slab 𝔫.cubeTest.hG hℓ
    (hX.stageSlabEquiv 𝔫.cubeTest.hG hℓ x).1 (hX.stageSlabEquiv 𝔫.cubeTest.hG hℓ x).2 b.2 hbi
  rw [Prod.mk.eta, MeasurableEquiv.symm_apply_apply, hx] at h
  exact (hV b (slabBonds_subset_offBoxBonds b.2)).symm.trans h

end MinimiserConstants.IsStageNumbers

/-! ### The rests of the old fields near `1` -/

namespace DensityTerm.ComponentForm

variable [CompactSpace G.carrier] {n : ℕ} {t : CoreTerm C G n} {f : t.ComponentForm}
  {θ : ℕ → ℝ≥0∞}

/-- A term whose reference measures charge the fields near `1` has a field: no measure of a
component is zero. -/
theorem ChargesNearOne.nonempty_field (hf : f.ChargesNearOne θ) : Nonempty t.Field :=
  ⟨f.fibrePoint (fun X ↦ (nonempty_of_measure_ne_zero (hf X 1 one_pos)).some) 1⟩

/-- **The old fields near `1` are not null among the rests of a block, whatever the field near the
component is** (Core, `def:density`(iv), `lem:stage-coordinates`(iii), `thm:r-operation`(v)): for a
block `B` of the old fields of `X` and `η > 0` there is a measurable set `R₀` of rests of finite
measure, such that for every Haar field `w` near `X` the rests `r ∈ R₀` of the fields of the term
with the parameters `(w, r)` at which the data of `X` are near `1` are not a null set. -/
theorem HaarBlock.exists_measurableSet_restMeasure_ne_zero {X : t.label.largeComponents}
    {κ : Type} [Fintype κ] {bond : κ → C.toScales.Bond} (B : f.HaarBlock X κ bond)
    (P : ROperationParams) (hf : f.ChargesNearOne θ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ R₀ : Set B.factor.Rest, MeasurableSet R₀ ∧ B.factor.restMeasure R₀ < ∞ ∧
      ∀ w : t.label.nearHaarBonds P X → G.carrier,
        B.factor.restMeasure {r | r ∈ R₀ ∧
          ∃ y : t.Field, B.localParam P y = (w, r) ∧ t.NearOneOn X θ η y} ≠ 0 := by
  obtain ⟨y₀⟩ := hf.nonempty_field
  obtain ⟨R₀, hR₀, hfin, h⟩ := B.factor.exists_measurableSet_inter_image_rest_ne_zero (hf X η hη)
  refine ⟨R₀, hR₀, hfin, fun w ↦ mt (measure_mono_null ?_) h⟩
  rintro _ ⟨hr, φ, hφ, rfl⟩
  refine ⟨hr, f.ofNearFields P X y₀ (w, φ), ?_, hφ _ (split_ofNearFields_snd_self ..)⟩
  rw [HaarBlock.localParam, nearFields_ofNearFields, split_ofNearFields_snd_self]

/-- **The data of the order `n` on the Haar distributed bonds near a component are the near field of
its parameters** (Core, `def:density`(iv)). -/
theorem StateLocal.data_apply_of_localParam_eq (hs : f.StateLocal) {X : t.label.largeComponents}
    {κ : Type} [Fintype κ] {bond : κ → C.toScales.Bond} {B : f.HaarBlock X κ bond}
    {P : ROperationParams} {y : t.Field} {w : t.label.nearHaarBonds P X → G.carrier}
    {ρ : B.factor.Rest} (h : B.localParam P y = (w, ρ)) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ t.label.nearHaarBonds P X) : t.data y n b.1 b.2 = w ⟨b, hb⟩ := by
  rw [hs.data_self, f.toBlock_eq, GField.glue_of_mem (Label.mem_nearHaarBonds.1 hb).2]
  exact congrFun (congrArg Prod.fst h) ⟨b, hb⟩

end DensityTerm.ComponentForm

/-! ### Along a history -/

namespace ParameterConstants.TubeSetting

variable [CompactSpace G.carrier] [NeZero N] {L : ℕ} {PC : ParameterConstants L}
  (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The measures of the components of the terms of `F_{n+1} T ϱ^h_n` charge the fields near `1`**
(Core, `def:density`(iv), `lem:step-term`), along every history, for `𝔤 ≠ 0`, with the distance
`δ̄_j` on the layer `j`: those of `ϱ^h_n` do (`chargesNearOne_historyForm`), and the step keeps
it. -/
theorem chargesNearOne_freshForm_historyForm [Nontrivial (LieSpace 𝔇.c.hG)]
    (htest : S.IsTestedOperationNumbers 𝔇) (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n + 1 ≤ S.k)
    (i : (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).Index) :
    (𝔇.freshForm (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n) i).ChargesNearOne fun j ↦ ENNReal.ofReal (𝔇.δ j) :=
  𝔇.chargesNearOne_freshForm
    (fun t ↦ (S.isSpaced_label_historyDensity 𝔇 β x n (Nat.le_of_succ_le hn) t).confinedRelics)
    (fun j ↦ ENNReal.ofReal_pos.2 (hR.δ_pos j))
    (S.chargesNearOne_historyForm 𝔇 β x htest hR hop hx n (Nat.le_of_succ_le hn)) hn _ i

/-- **The data of a term of `F_{n+1} T ϱ^h_n` which are near `1` on a component on which the
operation acts are old data near `1`** (Core, `def:treated-components`(iv), `prop:last-tests`): the
relic regions which meet the component lie in the old region `Z_h` (`relic_subset_Z_oldOrder`), and
`δ̄_j ≤ δ̄_{n+1}`. -/
theorem isOldDataNear_data_of_nearOneOn (hR : S.IsRunData 𝔇) (hreg : S.HasRegularHistories 𝔇)
    {n : ℕ} (hn : n + 1 ≤ S.k)
    (i : (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn (historyCoeff β x n)).Index)
    {X : Finset (S.cubeSystem.pi (n + 1)
      ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
        (historyCoeff β x n)).term i).label.ord_le).Idx}
    (hX : X ∈ S.historyOldComponents 𝔇 β x n hn i) {η : ℝ≥0∞}
    {y : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).Field}
    (hy : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).NearOneOn X (fun j ↦ ENNReal.ofReal (𝔇.δ j)) η y) :
    ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.IsOldDataNear (𝔇.op (n + 1)) X
        (ENNReal.ofReal (𝔇.δ (n + 1))) η
        (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
          (historyCoeff β x n)).term i).data y) :=
  hy.data_le_of_relics_subset (fun _ hj ↦ ENNReal.ofReal_le_ofReal (hreg.δ_le hR hj.le))
    fun _ hq hqX ↦ (S.relic_subset_Z_oldOrder 𝔇 β x hn i hX hq hqX).2

/-- **The stages of the operation have room along a history** (Core, `thm:r-operation`(i), (v),
`lem:stage-coordinates`, `prop:last-tests`, `prop:preparatory-tests`), for the numbers
`IsStageRoomNumbers`: there is a measurable set `R₀` of rests of finite measure, such that for
almost every field `W` on the bonds of `X` off its box which some field `V` of the order `n + 1`
with `χ_{n+1}(X)(V) ≠ 0` extends, the rests `r ∈ R₀` with the following property are not null: at
some old field `y` with the Haar field `W_near` near `X` and the rest `r`, there are variables `o`
of the top level at which, with `W_slab` on the slab, every stage has room along the chain at the
data of the label (`Label.IsSmallOld.IsStageChainRoom`).

The proof gives the last property for every `W`.  The old fields are near `1` off the relic regions
only: on a relic region of the order `m` they are within `δ̄_m` of `1`, and the relic regions of a
component on which the operation acts lie in its old region.

The Core does not state the theorem: it is the property of its construction with which the masses of
the new terms do not vanish.  The other hypotheses do not bound `a_⋆ > 0` from below, whereas room
asks for plaquettes below `2 a_⋆`; `hroom` says that the couplings are small against `a_⋆`, as in
the Core, which chooses their bound after it (`sec:constants`, `eq:a-star`). -/
theorem exists_isStageChainRoom_historyDensity
    (hroom : S.IsStageRoomNumbers 𝔇) (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n + 1 ≤ S.k)
    (i : (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).Index)
    (X : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.largeComponents)
    (hS : X.1 ∈ S.historyOldComponents 𝔇 β x n hn i)
    (hXo : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.IsSmallOld
      (𝔇.op (n + 1)).toOperationParams X)
    (B : (𝔇.freshForm (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n) i).HaarBlock X
      (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.stageHaarIndex (𝔇.op (n + 1)).toOperationParams X)
      (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.stageHaarBond (𝔇.op (n + 1)).toOperationParams X)) {c : ℝ}
    (hc : 𝔇.c.minimiser.IsStageConstant 𝔇.c.hr 𝔇.c.hG c)
    (hN : 𝔇.c.minimiser.IsStageNumbers 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc c
      (𝔇.c.stageNumbers (S.parameterSystem x).coupling) (𝔇.op (n + 1)) (n + 1))
    (hℓ : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term i).label.IsolatedRelics) :
    ∃ R₀ : Set B.factor.Rest, MeasurableSet R₀ ∧ B.factor.restMeasure R₀ < ⊤ ∧
      ∀ᵐ W ∂(Measure.pi fun _ : ((𝔇.fresh (S.historyForm 𝔇 β x n
          (Nat.le_of_succ_le hn)) hn (historyCoeff β x n)).term i).label.offBoxBonds
            (𝔇.op (n + 1)) X ↦ haar G),
        ∀ V : GField G (S.cubeSystem.cellNum (n + 1)),
          GField.restrict (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
            (historyCoeff β x n)).term i).label.offBoxBonds (𝔇.op (n + 1)) X) V = W →
          (𝔇.c.stageNumbers (S.parameterSystem x).coupling).toHistoryTests.regionTest (n + 1)
              (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
                (historyCoeff β x n)).term i).label.ord_le)
              ((S.cubeSystem.pi (n + 1) ((𝔇.fresh (S.historyForm 𝔇 β x n
                (Nat.le_of_succ_le hn)) hn (historyCoeff β x n)).term i).label.ord_le).unionSites
                  X) V ≠ 0 →
            B.factor.restMeasure {r | r ∈ R₀ ∧
              ∃ y : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
                  (historyCoeff β x n)).term i).Field,
                B.localParam (𝔇.op (n + 1)) y = ((((𝔇.fresh (S.historyForm 𝔇 β x n
                  (Nat.le_of_succ_le hn)) hn (historyCoeff β x n)).term i).label.offBoxEquiv
                    (𝔇.op (n + 1)) X G W).2, r) ∧
                ∃ o, hXo.IsStageChainRoom 𝔇.hL (𝔇.c.stageNumbers (S.parameterSystem x).coupling)
                  (((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
                    (historyCoeff β x n)).term i).data y)
                  ((hXo.stageSlabEquiv
                    (𝔇.c.stageNumbers (S.parameterSystem x).coupling).cubeTest.hG hℓ).symm
                    ((((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
                      (historyCoeff β x n)).term i).label.offBoxEquiv (𝔇.op (n + 1)) X G W).1,
                      o))} ≠ 0 := by
  have := hroom.nontrivial_lieSpace
  obtain ⟨η, hη, hlast⟩ := hroom.exists_forall_hasStageRoomAt_depth hR hop hx hXo
  obtain ⟨R₀, hR₀, hfin, hne⟩ := B.exists_measurableSet_restMeasure_ne_zero (𝔇.op (n + 1))
    (S.chargesNearOne_freshForm_historyForm 𝔇 β x hroom.toIsTestedOperationNumbers hR hop hx hn i)
    hη
  refine ⟨R₀, hR₀, hfin, .of_forall fun W V hVW hV ↦ ?_⟩
  subst hVW
  intro h₀
  apply hne
  · refine measure_mono_null ?_ h₀
    rintro r ⟨hr, y, hy, hnear⟩
    refine ⟨hr, y, hy, ?_⟩
    obtain ⟨W, hWV, hWold, hW⟩ :=
      hlast V hV _ (S.isOldDataNear_data_of_nearOneOn 𝔇 β x hR hreg hn i hS hnear)
    have hs := 𝔇.stateLocal_freshForm (S.stateLocal_historyForm 𝔇 β x n _) hn
      (historyCoeff β x n) i
    exact hN.exists_isStageChainRoom_of_hasStageRoomAt hc hXo 𝔇.hL hℓ
      (hop.two_mul_aStar_le_a₁v _ hn) (by linarith [(𝔇.op (n + 1)).aStar_pos])
      (hroom.passesStageRoom hR hop hx hXo)
      (fun b hb ↦ hs.data_apply_of_localParam_eq hy hb) hWV hWold hW

@[deprecated (since := "2027-01-02")]
alias exists_isStageChainRoom_historyDensity_of_isStageRoomNumbers :=
  exists_isStageChainRoom_historyDensity

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
