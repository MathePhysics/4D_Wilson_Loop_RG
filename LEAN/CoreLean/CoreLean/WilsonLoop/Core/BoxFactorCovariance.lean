module

public import CoreLean.WilsonLoop.Core.BoxDensityCovariance
public import CoreLean.WilsonLoop.Core.BoxGaugeCovariance
public import CoreLean.WilsonLoop.Core.BoxStageInvariance
public import CoreLean.WilsonLoop.Core.BoxWeightLocality

/-!
# The factor of the box is gauge invariant

The factor `φ_Λ = χ_{n,Λ} χ' χ_{h,1/2}` of the box of a small and old component `X` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`(i), `def:box-fluctuation`) is invariant
under the gauge transformations `w` of the fine lattice, acting on the data of all scales.

Let `u'` be the correction of the action of `w` on `T^{(n)}` which preserves the slice of the gauge
tree `G_r` (`Label.IsSmallOld.exists_isSliceCorrection`), and `v` its extension to the fine lattice,
constant on the cells of `T^{(n)}`.

* `χ_{n,Λ}` is invariant (`CubeTestParams.boxTestFactor_smul`), and `U^r_0` is transformed by `v`
  (`CubeTestParams.boxMinimiser_smul`).  As `v = k` is constant on `Λ_X`, the gauge transformation
  `u₀` becomes `k u₀ k⁻¹` there (`CubeTestParams.gauge_gauge_boxGauge`), so that
  `U^♮_0 = (U^r_0)^{u₀}` is transformed by `v` too; so are its averages, the reference data, on the
  bonds in `X` (`Label.IsSmallOld.boxReferenceData_smul_apply`).
* **The gauge of `def:box-fluctuation`(iv).**  The reference data are transformed by `v` and the
  data by `w`, and these agree at the ends outside `Λ_X` of the bonds of `T^r_0` and `𝐁₀`: only the
  bonds of the scale `n` have such ends (`Label.IsSmallOld.centre_mem_treatedBox_of_mem`), and `u'`
  is `w` there.  So the data in the gauge of (iv) are transformed by the transformation equal to
  `v` at the points of the layers and to `w` elsewhere (`Label.boxGaugedData_gauge`), and `V'` is
  conjugated on `𝐁₀`: `χ'` is invariant.
* **The last test.**  The data `D_h` are the data in the gauge of (iv) on the bonds which meet
  `W_h^{∼1}`, and `1` elsewhere.  The transformation is the constant value `k` of `u'` on `Λ_X` at
  the points of `T^{(h)}` in `W_h^{∼3} \ W_h^{∼1}`, and the problem of the sequence localised to
  `W_h^{∼3}` reads no bond of a scale `< h` which leaves `W_h^{∼1}`.  So where the problem reads
  them, the new data `D_h` are the transform of the old by the transformation equal to `k` off
  `W_h^{∼1}`, and the uniqueness of the minimiser gives the invariance of `χ_{h,1/2}`.

## Main statements

* `CoreLean.WilsonLoop.Label.boxGaugedData_gauge`,
  `Label.IsSmallOld.boxFluctuationTest_gauge`: the data in the gauge of `def:box-fluctuation`(iv),
  and `χ'`, under gauge transformations of the reference data and of the data.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxHalfTest_gauge`: the test `f_{h,1/2}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxFactor_gauge`: `φ_Λ(W^w) = φ_Λ(W)`, under the hypotheses
  of `thm:minimiser` for the sequences of `U_{n,X}` and `U_{h,1/2}`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxFactor_gauge_of_minimiserSetting`: the same in the
  setting of `thm:minimiser` for the tests.

## References

* Core, `def:box-fluctuation`, `def:r-operation`(i), `def:box-background`, `lem:problem-covariance`,
  `lem:average`(iii), `thm:minimiser`(ii), `lem:reduced-regions`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}

/-! ### The gauge of `def:box-fluctuation`(iv) -/

section TreeGauge

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {R : SignedPerm (Fin 4)}

open Classical in
variable (ℓ P X) in
/-- The gauge transformation equal to `v` at the points of the layers of the box and to `w`
elsewhere (used for the gauge of `def:box-fluctuation`(iv) of the Core). -/
def boxVerticesGauge (v w : Site C.size → G.carrier) : Site C.size → G.carrier := fun x ↦
  if x ∈ ℓ.boxVertices P X then v x else w x

theorem boxVerticesGauge_of_mem {v w : Site C.size → G.carrier} {x : Site C.size}
    (hx : x ∈ ℓ.boxVertices P X) : ℓ.boxVerticesGauge P X v w x = v x :=
  ite_eq_left hx

theorem boxVerticesGauge_of_notMem {v w : Site C.size → G.carrier} {x : Site C.size}
    (hx : x ∉ ℓ.boxVertices P X) : ℓ.boxVerticesGauge P X v w x = w x :=
  ite_eq_right hx

/-- Where `v` and `w` agree off the points of the layers, `boxVerticesGauge` is `v`. -/
theorem boxVerticesGauge_eq {v w : Site C.size → G.carrier} {x : Site C.size}
    (hx : x ∉ ℓ.boxVertices P X → v x = w x) : ℓ.boxVerticesGauge P X v w x = v x := by
  by_cases h : x ∈ ℓ.boxVertices P X
  · exact boxVerticesGauge_of_mem h
  · rw [boxVerticesGauge_of_notMem h, hx h]

variable {W₀ W : Data G C.toScales} {v w : Site C.size → G.carrier}
  (hvw : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P X R i hi, ∀ z ∈ bondEnds b,
    (C.cells i hi).centre z ∉ ℓ.boxVertices P X →
      v ((C.cells i hi).centre z) = w ((C.cells i hi).centre z))
include hvw

/-- **The gauge of `def:box-fluctuation`(iv) under gauge transformations** `v` of the reference data
and `w` of the data which agree at the ends of the bonds of `T^r_0` off the points of the layers: if
`u` is in the gauge for `(W₀, W)`, then `t u w⁻¹` is for `(W₀^v, W^w)`, `t` the transformation equal
to `v` at the points of the layers and to `w` elsewhere.  `IsBoxTreeGauge.mul` is the case
`w = 1`. -/
theorem IsBoxTreeGauge.gauge {u : Site C.size → G.carrier}
    (hu : ℓ.IsBoxTreeGauge P X R W₀ W u) :
    ℓ.IsBoxTreeGauge P X R (W₀.gauge v) (W.gauge w) (ℓ.boxVerticesGauge P X v w * u * w⁻¹) := by
  refine ⟨fun x hx ↦ ?_, fun i hi b hb ↦ ?_⟩
  · simp [boxVerticesGauge_of_notMem hx, hu.1 x hx]
  · rw [Data.gauge_gauge, inv_mul_cancel_right, ← Data.gauge_gauge, Data.gauge_apply_of_le _ _ hi,
      Data.gauge_apply_of_le W₀ _ hi]
    simp only [GField.gauge, hu.2 i hi b hb,
      boxVerticesGauge_eq (hvw i hi b hb _ (Sym2.mem_mk_left _ _)),
      boxVerticesGauge_eq (hvw i hi b hb _ (Sym2.mem_mk_right _ _))]

variable [CompactSpace G.carrier]

/-- **The data in the gauge of `def:box-fluctuation`(iv) under gauge transformations** `v` of the
reference data and `w` of the data which agree at the ends of the bonds of `T^r_0` off the points of
the layers, where this gauge exists and is unique for all data: they are transformed by the
transformation equal to `v` at the points of the layers and to `w` elsewhere.  The hypothesis `H` is
`IsSmallOld.existsUnique_isBoxTreeGauge` for a small and old component, whose box `Λ_X` does not
wrap around the torus. -/
theorem boxGaugedData_gauge (H : ∀ W₀ W : Data G C.toScales, ∃! u, ℓ.IsBoxTreeGauge P X R W₀ W u) :
    ℓ.boxGaugedData P X R (W₀.gauge v) (W.gauge w) =
      (ℓ.boxGaugedData P X R W₀ W).gauge (ℓ.boxVerticesGauge P X v w) := by
  have h := (H (W₀.gauge v) (W.gauge w)).unique (isBoxTreeGauge_boxTreeGauge H _ _)
    ((isBoxTreeGauge_boxTreeGauge H W₀ W).gauge hvw)
  rw [boxGaugedData_def, boxGaugedData_def, h, Data.gauge_gauge, Data.gauge_gauge,
    inv_mul_cancel_right]

end TreeGauge

namespace IsSmallOld

/-! ### The bonds of `T^r_0` and `𝐁₀` -/

section Bonds

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
  (hL : 28 ≤ C.L) {R : SignedPerm (Fin 4)} {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

include hX in
/-- **The bonds of `T^r_0` and of `𝐁₀` are bonds in `X` of the scales `≤ n`** (Core,
`def:box-fluctuation`(i), (iii)): they have an end in `Λ_X`. -/
theorem le_and_mem_bondsWithin_of_mem (hb : b ∈ ℓ.boxTree P X R i hi ∨ b ∈ hX.boxBonds hL i hi) :
    i ≤ n ∧ b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) := by
  have key : i ≤ n ∧ b ∈ C.bondsMeeting i hi (ℓ.treatedBox P X) := by
    rcases hb with hb | hb
    · refine ⟨?_, hX.boxTree_subset_bondsMeeting R i hi hb⟩
      by_contra h
      simp [boxTree_eq_empty_of_not fun h' : _ ∧ _ ↦ h h'.2] at hb
    · obtain ⟨hlayer, hmeet, -⟩ := (hX.mem_boxBonds hL).1 hb
      refine ⟨?_, Scales.bondsMeeting_mono sdiff_subset hmeet⟩
      by_contra h
      rw [DomainSeq.mem_layerBonds, stageSeq_Ω, stageΩ_depth hX.isActive.depth_lt.le,
        reducedΩ_of_gt (not_le.1 h)] at hlayer
      simpa using hlayer.1
  exact ⟨key.1, hX.bondsMeeting_treatedBox_subset_bondsWithin hi key.1 key.2⟩

include hX in
/-- **The bonds in `X` of the layers `i < n` of the last sequence of `X` have both ends in
`P_1 = Z''_n`** (Core, `lem:reduced-regions`): they have no end in `Ω''_{i+1}`, whose complement in
`X` lies in `Z''_n`. -/
theorem centre_mem_boxShell_one_of_mem_layerBonds
    (hb : b ∈ (hX.stageSeq hL P.depth).layerBonds i hi)
    (hbX : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X)) (hin : i < n)
    {z : Site (C.cellNum i)} (hz : z ∈ bondEnds b) :
    (C.cells i hi).centre z ∈ ℓ.boxShell P X 1 := by
  have hN := hX.isActive.depth_lt.le
  rw [DomainSeq.mem_layerBonds, stageSeq_Ω, stageΩ_depth hN, stageΩ_depth hN] at hb
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbX
  have hzX : (C.cells i hi).centre z ∈ (C.pi n ℓ.ord_le).unionSites X := by
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    exacts [h₁, h₂]
  have hzΩ : (C.cells i hi).centre z ∉ ℓ.reducedΩ P X (i + 1) := by
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    exacts [hb.2.1, hb.2.2]
  rcases lt_or_ge (P.oldOrder n) (i + 1) with h | h
  · have hzZ := not_not.1 (mt (mem_reducedΩ_iff_of_mem_unionSites h hzX).2 hzΩ)
    rw [← boxShell_succ_sub_eq_reducedRegion h hin] at hzZ
    exact hX.boxShell_subset_of_le (by omega) hzZ
  · rw [reducedΩ_of_le_oldOrder h] at hzΩ
    have hzW := oldNbhd_mono (Nat.zero_le 1) (hX.sdiff_Ω_oldOrder_subset
      (mem_sdiff.2 ⟨hzX, fun h' ↦ hzΩ (ℓ.toDomainSeq.Ω_anti h h')⟩))
    rw [← boxShell_of_depth_lt ℓ X (Nat.lt_succ_self _)] at hzW
    exact hX.boxShell_subset_of_le (by omega) hzW

include hX in
/-- **The bonds of `T^r_0` and of `𝐁₀` of the scales `i < n` have both ends in `P_1 = Z''_n`**
(Core, `def:box-fluctuation`(i), (iii), `lem:reduced-regions`): they are bonds in `X` of the layers
of the last sequence. -/
theorem centre_mem_boxShell_one_of_mem (hb : b ∈ ℓ.boxTree P X R i hi ∨ b ∈ hX.boxBonds hL i hi)
    (hin : i < n) {z : Site (C.cellNum i)} (hz : z ∈ bondEnds b) :
    (C.cells i hi).centre z ∈ ℓ.boxShell P X 1 :=
  hX.centre_mem_boxShell_one_of_mem_layerBonds hL
    (hb.elim (fun h ↦ hX.boxTree_subset_layerBonds hL R i hi h) fun h ↦
      ((hX.mem_boxBonds hL).1 h).1)
    (hX.le_and_mem_bondsWithin_of_mem hL hb).2 hin hz

include hX in
/-- The bonds of `T^r_0` and of `𝐁₀` of the scales `i < n` have both ends in `Λ_X`
(`centre_mem_boxShell_one_of_mem`, `Z''_n ⊆ Λ_X`). -/
theorem centre_mem_treatedBox_of_mem (hb : b ∈ ℓ.boxTree P X R i hi ∨ b ∈ hX.boxBonds hL i hi)
    (hin : i < n) {z : Site (C.cellNum i)} (hz : z ∈ bondEnds b) :
    (C.cells i hi).centre z ∈ ℓ.treatedBox P X := by
  rw [← boxShell_zero ℓ P X]
  exact hX.boxShell_subset_of_le (Nat.zero_le _) (hX.centre_mem_boxShell_one_of_mem hL hb hin hz)

end Bonds

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) [CompactSpace G.carrier]

/-! ### The test `χ'` -/

/-- **`χ'` is invariant under gauge transformations** `v` of the reference data and `w` of the data
which agree at the ends outside `Λ_X` of the bonds of `T^r_0` and `𝐁₀` (Core,
`def:box-fluctuation`(iv)): `V'` is conjugated on `𝐁₀`.
`boxFluctuationTest_gauge_reference_of_treatedBox` is the case `w = 1`. -/
theorem boxFluctuationTest_gauge (R : SignedPerm (Fin 4)) (W₀ W : Data G C.toScales)
    {v w : Site C.size → G.carrier}
    (hvw : ∀ i (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)),
      b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨ b ∈ hX.boxBonds hL i hi →
      ∀ z ∈ bondEnds b, (C.cells i hi).centre z ∉ ℓ.treatedBox P.toOperationParams X →
        v ((C.cells i hi).centre z) = w ((C.cells i hi).centre z)) :
    hX.boxFluctuationTest hL R (W₀.gauge v) (W.gauge w) = hX.boxFluctuationTest hL R W₀ W := by
  have hends : ∀ i (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)),
      b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨ b ∈ hX.boxBonds hL i hi →
      ∀ z ∈ bondEnds b, (C.cells i hi).centre z ∉ ℓ.boxVertices P.toOperationParams X →
        v ((C.cells i hi).centre z) = w ((C.cells i hi).centre z) := fun i hi b hb z hz hzV ↦
    hvw i hi b hb z hz fun hzΛ ↦
      hzV (hX.centre_mem_boxVertices_of_mem hL R hi hb (Sym2.mem_iff.1 hz) hzΛ)
  refine hX.boxFluctuationTest_eq_of_forall_iff hL fun i hi b hb ↦ ?_
  have e : W₀.gauge v i b.1 b.2 =
      W₀.gauge (ℓ.boxVerticesGauge P.toOperationParams X v w) i b.1 b.2 := by
    rw [Data.gauge_apply_of_le _ _ hi, Data.gauge_apply_of_le _ _ hi]
    simp only [GField.gauge, boxVerticesGauge_eq (hends i hi b (.inr hb) _ (Sym2.mem_mk_left _ _)),
      boxVerticesGauge_eq (hends i hi b (.inr hb) _ (Sym2.mem_mk_right _ _))]
  rw [IsBoxBondSmall, IsBoxBondSmall, boxFluctuation, boxFluctuation,
    boxGaugedData_gauge (fun i hi b hb ↦ hends i hi b (.inl hb))
      (hX.existsUnique_isBoxTreeGauge hL R), bondDeviation_congr rfl e, bondLog_congr rfl e,
    Data.gauge_apply_of_le _ _ hi, Data.gauge_apply_of_le _ _ hi, bondDeviation_gauge,
    norm_bondLog_gauge]

/-! ### The last test -/

section Half

variable [NeZero N] {𝔫 : StageNumbers C G} {B₃ : ℝ} (H : ℓ.BoxHalfMinimal P X 𝔫 B₃)
include hX hL

omit [NeZero N] [CompactSpace G.carrier] in
/-- **A bond of a layer of the sequence localised to `W_h^{∼3}` which leaves `W_h^{∼1}` is a bond of
the scale `h`, with its outer end in `W_h^{∼3}`** (Core, `def:box-fluctuation`(v),
`def:localised-sequence`): its end `z` off `W_h^{∼1}` lies in `W_h^{∼2}`, hence in the domains
`Ω_{i+1}(W_h^{∼3})` of the minimal sequence.  As `z` is not in the next domain of the localised
sequence, it would lie, for `i < h`, off `Ω_{i+1} ⊃ Ω_h`, so in `X \ Ω_h ⊂ W_h`. -/
theorem eq_oldOrder_of_mem_layerBonds_boxHalfSeq [CompactSpace G.carrier] {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (ℓ.boxHalfSeq P X 𝔫).layerBonds i hi)
    (hm : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) {z : Site (C.cellNum i)}
    (hz : z ∈ bondEnds b) (hzW : (C.cells i hi).centre z ∉ ℓ.oldNbhd X (P.oldOrder n) 1) :
    i = P.oldOrder n ∧ (C.cells i hi).centre z ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := by
  obtain ⟨hmeet, hb₁, hb₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
  have hzΩ : (C.cells i hi).centre z ∉ (ℓ.boxHalfSeq P X 𝔫).Ω (i + 1) := by
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    exacts [hb₁, hb₂]
  have hih : i ≤ P.oldOrder n := by
    by_contra h
    have e : (ℓ.boxHalfSeq P X 𝔫).Ω i = ∅ := DomainSeq.localisedSeq_Ω_of_lt (not_le.1 h)
    simp [e] at hmeet
  have hz2 : (C.cells i hi).centre z ∈ ℓ.oldNbhd X (P.oldOrder n) 2 := by
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1
      (bondsMeeting_oldNbhd_subset_bondsWithin hi (by omega) 1 hm)
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    exacts [h₁, h₂]
  refine ⟨hih.antisymm (not_lt.1 fun hlt ↦ hzW ?_), oldNbhd_mono (by norm_num) hz2⟩
  have hmin := oldNbhd_subset_minimalDomain_of_subset (k := 2) hL 𝔫.M₁_le 𝔫.eMc_add_two_le
    hX.oldOrder_lt hih Subset.rfl hz2
  have e : (ℓ.boxHalfSeq P X 𝔫).Ω (i + 1) = ℓ.toDomainSeq.Ω (i + 1) ∩
      minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ (ℓ.oldNbhd X (P.oldOrder n) 3)
        (i + 1) :=
    DomainSeq.localisedSeq_Ω_of_le (Nat.succ_le_of_lt hlt)
  rw [e, mem_inter, not_and'] at hzΩ
  exact oldNbhd_mono (Nat.zero_le 1) (hX.sdiff_Ω_oldOrder_subset (mem_sdiff.2
    ⟨hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num) hz2,
      fun h ↦ hzΩ hmin (ℓ.toDomainSeq.Ω_anti (Nat.succ_le_of_lt hlt) h)⟩))

include H in
/-- **The test `f_{h,1/2}` is invariant under the gauge transformations `t` constant at the points
of `T^{(h)}` in `W_h^{∼3} \ W_h^{∼1}`** (Core, `def:box-fluctuation`(v), `lem:problem-covariance`,
`thm:minimiser`(ii)).  Let `t'` be `t` on `W_h^{∼1}` and the constant value `k` off it.  The data
`D_h` at `W^t` are those at `W` transformed by `t'` where the problem reads them: both are `1` on
the bonds with no end in `W_h^{∼1}`, and a bond of the layers which leaves `W_h^{∼1}` is a bond of
`T^{(h)}` with its outer end in `W_h^{∼3}` (`eq_oldOrder_of_mem_layerBonds_boxHalfSeq`). -/
theorem boxHalfTest_gauge (W : Data G C.toScales) {t : Site C.size → G.carrier} {k : G.carrier}
    (ht : ∀ z : Site (C.cellNum (P.oldOrder n)),
      (C.cells _ (hX.oldOrder_lt.le.trans ℓ.ord_le)).centre z ∈ ℓ.oldNbhd X (P.oldOrder n) 3 →
      (C.cells _ (hX.oldOrder_lt.le.trans ℓ.ord_le)).centre z ∉ ℓ.oldNbhd X (P.oldOrder n) 1 →
        t ((C.cells _ (hX.oldOrder_lt.le.trans ℓ.ord_le)).centre z) = k) :
    ℓ.boxHalfTest P X 𝔫 (W.gauge t) = ℓ.boxHalfTest P X 𝔫 W := by
  classical
  set t' : Site C.size → G.carrier := fun x ↦ if x ∈ ℓ.oldNbhd X (P.oldOrder n) 1 then t x else k
  have ht'k {x : Site C.size} (hx : x ∉ ℓ.oldNbhd X (P.oldOrder n) 1) : t' x = k :=
    ite_eq_right hx
  -- both data are `1` on the bonds with no end in `W_h^{∼1}`
  have hout {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
      (hb : b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
      ℓ.boxHalfData P X (W.gauge t) i b.1 b.2 =
        (ℓ.boxHalfData P X W).gauge t' i b.1 b.2 := by
    obtain ⟨h₁, h₂⟩ := not_or.1 (mt Scales.mem_bondsMeeting.2 hb)
    rw [boxHalfData_of_notMem hi hb, Data.gauge_apply_of_le _ _ hi]
    simp only [GField.gauge, boxHalfData_of_notMem hi hb, ht'k h₁, mul_one]
    exact (mul_inv_cancel k).symm.trans (congrArg (k * ·⁻¹) (ht'k h₂).symm)
  have hlayers : (ℓ.boxHalfData P X (W.gauge t)).EqOnLayers (ℓ.boxHalfSeq P X 𝔫) univ
      ((ℓ.boxHalfData P X W).gauge t') := ⟨fun i hi b hb _ _ ↦ by
    by_cases hm : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)
    swap
    · exact hout hi hm
    have key : ∀ z ∈ bondEnds b,
        t' ((C.cells i hi).centre z) = t ((C.cells i hi).centre z) := fun z hz ↦ by
      by_cases hzW : (C.cells i hi).centre z ∈ ℓ.oldNbhd X (P.oldOrder n) 1
      · exact ite_eq_left hzW
      · obtain ⟨rfl, hz3⟩ := hX.eq_oldOrder_of_mem_layerBonds_boxHalfSeq hL hi hb hm hz hzW
        exact (ht'k hzW).trans (ht z hz3 hzW).symm
    rw [boxHalfData_of_mem hi hm, Data.gauge_apply_of_le _ _ hi, Data.gauge_apply_of_le _ _ hi]
    simp only [GField.gauge, boxHalfData_of_mem hi hm, key _ (Sym2.mem_mk_left _ _),
      key _ (Sym2.mem_mk_right _ _)]⟩
  have hreg {ε : ℝ} : IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫)
        (ℓ.boxHalfSites P X) (ℓ.boxHalfData P X (W.gauge t)) ε ↔
      IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X)
        (ℓ.boxHalfData P X W) ε :=
    (hlayers.isRegularData_iff_of_univ H.two_mul_L_le).trans (isRegularData_gauge_iff _ _ _ _ _ _)
  by_cases hW : ℓ.IsBoxHalfRegular P X 𝔫 W
  swap
  · rw [boxHalfTest_of_not_isBoxHalfRegular hW,
      boxHalfTest_of_not_isBoxHalfRegular fun h ↦ hW ⟨hreg.1 h.1, hreg.1 h.2⟩]
  have hW' : ℓ.IsBoxHalfRegular P X 𝔫 (W.gauge t) := ⟨hreg.2 hW.1, hreg.2 hW.2⟩
  have hback : ∀ b ∉ bondsIn (ℓ.boxHalfSites P X),
      (ℓ.boxHalfData P X (W.gauge t)).background b.1 b.2 =
        ((ℓ.boxHalfData P X W).gauge t').background b.1 b.2 := fun b hb ↦ by
    by_cases hbP : b ∈ bondsIn ℓ.supportPlus
    swap
    · -- a bond off `W⁺` is one of the layer zero
      have h₁ := not_or.1 (mt (ℓ.hasCollar_supportPlus.containsΩOneBonds b) hbP)
      exact hlayers.background_apply_eq (mem_bondsIn.2 ⟨mem_univ _, mem_univ _⟩)
        ⟨fun h ↦ h₁.1 (DomainSeq.localisedSeq_Ω_subset 1 h),
          fun h ↦ h₁.2 (DomainSeq.localisedSeq_Ω_subset 1 h)⟩
    rw [Data.background_apply, Data.background_apply]
    refine hout (b := (b.1, b.2.cast C.cellNum_zero.symm)) (Nat.zero_le _) fun hm ↦ hb ?_
    refine mem_bondsIn.2 (and_and_and_comm.1 ⟨?_, mem_bondsIn.1 hbP⟩ |>.imp mem_inter.2 mem_inter.2)
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1
      (bondsMeeting_oldNbhd_subset_bondsWithin (Nat.zero_le _) (Nat.zero_le _) 1 hm)
    exact ⟨C.centre_cells_zero_cast b.2 ▸ oldNbhd_mono (by norm_num) h₁,
      C.centre_cells_zero_cast_add_unit b.2 b.1 ▸ oldNbhd_mono (by norm_num) h₂⟩
  obtain ⟨g, hg⟩ := DomainSeq.MinimiserUniquenessHyp.exists_axialMinimiser_eq_gauge H 𝔫.𝔱 hW.2
    hW'.2 t' ⟨hlayers.of_univ _, hback⟩
  rw [boxHalfTest_of_isBoxHalfRegular hW, boxHalfTest_of_isBoxHalfRegular hW', boxHalfMinimiser,
    boxHalfMinimiser, DomainSeq.MinimiserUniquenessHyp.measurableAxialMinimiser_eq H, hg,
    C.plaqTestValue_gauge _ hX.boxHalfRegion_subset_boxHalfSites]

end Half

/-! ### The factor of the box -/

section Factor

variable [NeZero N] {𝔫 : StageNumbers C G} {B₃ B₃' : ℝ}
  (H : (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).MinimiserUniquenessHyp
    𝔫.cubeTest.hr ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v B₃)

omit [NeZero N] in
include hX in
/-- **The averages of a transformed field on `X`, continued by `1`, are the transforms of the
averages of the field, continued by `1`**, on the bonds in `X` of the scales `≤ n` (Core,
`def:box-fluctuation`(i), `lem:average`(ii), (iii)). -/
theorem averages_extend_gauge_apply (U : SupportField G ((C.pi n ℓ.ord_le).unionSites X))
    (v : Site C.size → G.carrier) {i : ℕ} (hi : i ≤ C.k) (hin : i ≤ n)
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X)) :
    Data.averages 𝔫.cubeTest.hr ((U.gauge v).extend 1) i b.1 b.2 =
      (Data.averages 𝔫.cubeTest.hr (U.extend 1)).gauge v i b.1 b.2 := by
  have h : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) ((U.gauge v).extend 1)
      ((U.extend 1).gauge v) := by
    rw [← SupportField.extend_gauge]
    exact fun _ hb ↦ SupportField.extend_congr _ _ _ hb
  rw [← Data.averages_gauge]
  exact (h.eqOnBondsUpTo_averages 𝔫.cubeTest.hr
    (hX.isUnion_r.of_dvd (C.cells_side_dvd_r _))).apply_eq hin hb

include hX hL H in
/-- **The reference data `V_0` of the box under the gauge transformations** (Core,
`def:box-fluctuation`(i), `prop:box-background`(iv)).  Let `u'` be the correction of a gauge
transformation `u` of `T^{(n)}` which preserves the slice of the box, and `v` its extension to the
fine lattice, constant on the cells of `T^{(n)}`, with `v = k` on `Λ_X`.  Then `U^r_0` is
transformed by `v` and `u₀` becomes `k u₀ k⁻¹` on `Λ_X`, so that `U^♮_0 = (U^r_0)^{u₀}` is
transformed by `v`, and so are its averages on the bonds in `X` of the scales `≤ n`. -/
theorem boxReferenceData_smul_apply (hM₁ : 1 ≤ 𝔫.cubeTest.M₁) {R : SignedPerm (Fin 4)} {s : ℝ}
    {V : GField G (C.cellNum n)} {u u' : GaugeTransform G.carrier (C.cellNum n)}
    (hu : GaugeTransform.IsSliceCorrection (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n)))
      (ℓ.boxGaugeTreeAt P X R : Set (Fin 4 × Site (C.cellNum n))) u u')
    (hd : ℓ.IsBoxDefinedAt P X 𝔫 R s V) {k : G.carrier}
    (hk : ∀ x ∈ ℓ.treatedBox P.toOperationParams X, (C.cells n ℓ.ord_le).blockConst u' x = k)
    {i : ℕ} (hi : i ≤ C.k) (hin : i ≤ n) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X)) :
    ℓ.boxReferenceData P X 𝔫 R s (u • V) i b.1 b.2 =
      (ℓ.boxReferenceData P X 𝔫 R s V).gauge ((C.cells n ℓ.ord_le).blockConst u') i b.1 b.2 := by
  set v := (C.cells n ℓ.ord_le).blockConst u'
  have hΛ := hX.isUnion_treatedBox
  have hΛ' := hΛ.of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  set U := (ℓ.boxMinimiserAt P X 𝔫 R s V).extend 1
  -- in `X` the continued configuration is transformed by `v`
  have hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X)
      ((ℓ.boxMinimiserAt P X 𝔫 R s (u • V)).extend 1) (U.gauge v) := by
    rw [boxMinimiserAt, CubeTestParams.boxMinimiser_smul H hu hd, ← SupportField.extend_gauge]
    exact fun _ hb ↦ SupportField.extend_congr _ _ _ hb
  have he := 𝔫.eMc_add_two_le
  have key : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) (ℓ.boxReferenceField P X 𝔫 R s (u • V))
      ((ℓ.boxReferenceField P X 𝔫 R s V).gauge v) := by
    rw [boxReferenceField, boxReferenceField, boxGaugeAt_eq, boxGaugeAt_eq,
      ← CubeTestParams.gauge_gauge_boxGauge hΛ' (CubeTestParams.hasCollar_freeSeq (by omega)
        𝔫.one_le_eMc hM₁ (by omega) hΛ) 𝔫.two_mul_L_le_mul_pow_eMc (by omega) hk,
      CubeTestParams.boxGauge_congr hΛ' fun b hb ↦
        hU b (bondsIn_mono hX.treatedBox_subset_unionSites hb)]
    exact fun b hb ↦ by simp only [GField.gauge, hU b hb]; rfl
  rw [boxReferenceData, boxReferenceData, ← Data.averages_gauge]
  exact (key.eqOnBondsUpTo_averages 𝔫.cubeTest.hr
    (hX.isUnion_r.of_dvd (C.cells_side_dvd_r _))).apply_eq hin hb

include H in
/-- **The factor `φ_Λ = χ_{n,Λ} χ' χ_{h,1/2}` of the box is gauge invariant** (Core,
`def:r-operation`(i), `def:box-fluctuation`, `lem:problem-covariance`), under every gauge
transformation `w` of the fine lattice, acting on the data of all scales, under the uniqueness
hypotheses of `thm:minimiser` for the sequences of `U_{n,X}` and of `U_{h,1/2}`, and for
`M₁ ≥ 1`. -/
theorem boxFactor_gauge (H' : ℓ.BoxHalfMinimal P X 𝔫 B₃') (hM₁ : 1 ≤ 𝔫.cubeTest.M₁)
    (R : SignedPerm (Fin 4)) (s : ℝ) (W : Data G C.toScales) (w : Site C.size → G.carrier) :
    hX.boxFactor hL 𝔫 R s (W.gauge w) = hX.boxFactor hL 𝔫 R s W := by
  set u : GaugeTransform G.carrier (C.cellNum n) :=
    .ofFun fun y ↦ w ((C.cells n ℓ.ord_le).centre y)
  obtain ⟨k, u', hk, hu⟩ := hX.exists_isSliceCorrection R u
  have hWn : W.gauge w n = u • W n := Data.gauge_apply_of_le _ _ ℓ.ord_le
  have hdef : ℓ.IsBoxDefinedAt P X 𝔫 R s (W.gauge w n) ↔ ℓ.IsBoxDefinedAt P X 𝔫 R s (W n) := by
    rw [hWn]
    exact CubeTestParams.isBoxDefined_smul_iff H hu
  by_cases hd : ℓ.IsBoxDefinedAt P X 𝔫 R s (W n)
  swap
  · rw [boxFactor_of_not_isBoxDefinedAt hd, boxFactor_of_not_isBoxDefinedAt (hdef.not.2 hd)]
  -- the extension of the correction to the fine lattice
  set v : Site C.size → G.carrier := (C.cells n ℓ.ord_le).blockConst u'
  have hΛ := hX.isUnion_treatedBox.of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  have hvk : ∀ x ∈ ℓ.treatedBox P.toOperationParams X, v x = k := fun x hx ↦
    hk _ (CubeGrid.mem_pointsIn.2 ((hΛ.centre_mem_iff _).2 (hΛ x hx)))
  -- it is `w` at the ends outside `Λ_X` of the bonds of `T^r_0` and `𝐁₀`
  have hvw : ∀ i (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)),
      b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨ b ∈ hX.boxBonds hL i hi →
      ∀ z ∈ bondEnds b, (C.cells i hi).centre z ∉ ℓ.treatedBox P.toOperationParams X →
        v ((C.cells i hi).centre z) = w ((C.cells i hi).centre z) := fun i hi b hb z hz hzΛ ↦ by
    obtain rfl : i = n := (hX.le_and_mem_bondsWithin_of_mem hL hb).1.antisymm
      (not_lt.1 fun hin ↦ hzΛ (hX.centre_mem_treatedBox_of_mem hL hb hin hz))
    exact ((C.cells i ℓ.ord_le).blockConst_centre u' z).trans
      (hu.eq_off z fun h ↦ hzΛ (CubeGrid.mem_pointsIn.1 h))
  have href : ∀ i (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)),
      b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨ b ∈ hX.boxBonds hL i hi →
      ℓ.boxReferenceData P X 𝔫 R s (W.gauge w n) i b.1 b.2 =
        (ℓ.boxReferenceData P X 𝔫 R s (W n)).gauge v i b.1 b.2 := fun i hi b hb ↦ by
    obtain ⟨hin, hbX⟩ := hX.le_and_mem_bondsWithin_of_mem hL hb
    rw [hWn]
    exact hX.boxReferenceData_smul_apply hL H hM₁ hu hd hvk hi hin hbX
  -- the three factors
  have h1 : ℓ.boxTestFactorAt P X 𝔫 (W.gauge w n) = ℓ.boxTestFactorAt P X 𝔫 (W n) := by
    rw [hWn]
    exact CubeTestParams.boxTestFactor_smul H sdiff_subset u _ _ _
  have h2 : hX.boxFluctuationTest hL R (ℓ.boxReferenceData P X 𝔫 R s (W.gauge w n)) (W.gauge w) =
      hX.boxFluctuationTest hL R (ℓ.boxReferenceData P X 𝔫 R s (W n)) W := by
    rw [hX.boxFluctuationTest_congr hL (W.gauge w) (fun i hi b hb ↦ href i hi b (.inl hb))
      fun i hi b hb ↦ href i hi b (.inr hb)]
    exact hX.boxFluctuationTest_gauge hL R _ W hvw
  have h3 : ℓ.boxHalfFactor P X 𝔫 R (ℓ.boxReferenceData P X 𝔫 R s (W.gauge w n)) (W.gauge w) =
      ℓ.boxHalfFactor P X 𝔫 R (ℓ.boxReferenceData P X 𝔫 R s (W n)) W := by
    rw [boxHalfFactor, boxHalfFactor, boxGaugedData_congr fun i hi b hb ↦ href i hi b (.inl hb),
      boxGaugedData_gauge (fun i hi b hb z hz hzV ↦ hvw i hi b (.inl hb) z hz fun hzΛ ↦
        hzV (hX.centre_mem_boxVertices_of_mem hL R hi (.inl hb) (Sym2.mem_iff.1 hz) hzΛ))
        (hX.existsUnique_isBoxTreeGauge hL R),
      hX.boxHalfTest_gauge hL H' _ (k := k) fun z hz3 hz1 ↦ ?_]
    -- a point of `T^{(h)}` in `W_h^{∼3} \ W_h^{∼1}` is a point of the layers in `Λ_X`
    have hN := hX.isActive.depth_lt
    have hN1 := P.one_le_depth
    have hh : n - P.oldOrder n = P.depth := by unfold OperationParams.oldOrder; omega
    have hshell : ℓ.boxShell P.toOperationParams X P.depth = ℓ.oldNbhd X (P.oldOrder n) 3 := by
      rw [boxShell_of_pos_of_le ℓ X hN1 le_rfl, show n - P.depth + 1 = P.oldOrder n + 1 from rfl,
        reducedRegion_of_le_baseOrder (Nat.lt_succ_self _) hX.isActive.oldOrder_lt_baseOrder
          (Nat.succ_le_of_lt hX.oldOrder_lt), Nat.succ_sub_one]
    rw [← hshell] at hz3
    rw [← boxShell_of_depth_lt ℓ X (Nat.lt_succ_self P.depth)] at hz1
    rw [boxVerticesGauge_of_mem (ℓ.centre_mem_boxVertices _ X _ le_rfl hX.oldOrder_lt.le
      (by rwa [hh]) (by rwa [hh]))]
    refine hvk _ ?_
    rw [← boxShell_zero ℓ P.toOperationParams X]
    exact hX.boxShell_subset_of_le (Nat.zero_le _) hz3
  rw [boxFactor_of_isBoxDefinedAt hd, boxFactor_of_isBoxDefinedAt (hdef.2 hd), h1, h2, h3]

/-- **The factor of the box is gauge invariant in the setting of `thm:minimiser` for the tests**
(`boxFactor_gauge`). -/
theorem boxFactor_gauge_of_minimiserSetting {ρ : ℝ} {L : ℕ} {K : MinimiserConstants G ρ L}
    {hr : G.IsLogRadius ρ} {hG : G.LieInput} {eMc : ℕ}
    (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc) (R : SignedPerm (Fin 4)) (s : ℝ)
    (W : Data G C.toScales) (w : Site C.size → G.carrier) :
    hX.boxFactor hL 𝔫 R s (W.gauge w) = hX.boxFactor hL 𝔫 R s W :=
  hX.boxFactor_gauge hL (hS.minimiserHyp_freeSeq ℓ.ord_le
    (hX.isUnion_r.of_dvd (C.pi_side_dvd_r _))).toMinimiserUniquenessHyp (hS.boxHalfMinimal hX)
    (hS.cubeTest_eq ▸ (by norm_num : 1 ≤ 10).trans K.ten_le_M₁) R s W w

end Factor

end IsSmallOld

end Label

end WilsonLoop

end CoreLean

end
