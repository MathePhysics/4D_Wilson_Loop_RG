module

public import CoreLean.WilsonLoop.Core.AwayFromOldRegion
public import CoreLean.WilsonLoop.Core.FluctuationJacobianAnalytic
public import CoreLean.WilsonLoop.Core.PlaquetteCells
public import CoreLean.WilsonLoop.Core.StageLayer
public import CoreLean.WilsonLoop.Core.TwoMinimisersNear

/-!
# One step of the data of the label at a real pair

`lem:label-data-real` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) is an induction
downwards in the stage `m`.  This file has the step from `m + 1` to `m`, `j = h + m`, for all real
data `V` of the stage `m + 1` and all coordinates `B = g_jB_j`, in a form which loses nothing in the
constants.

(i) The data `V'` of the stage `m` (`Label.IsSmallOld.realStageStep`) differ from `V` on `𝖻(D_j)`
only, and there `M(V'_j) = V_{j+1}` on `𝖼(D_j)`, by `thm:fluctuation-coordinates`(i).  So at every
bond off `𝖻(D_j)` the datum of a plaquette is the same for the two stages, and the plaquettes
without a bond of `𝖻(D_j)` are plaquettes of the data of the stage `m + 1`.  The others are near the
plaquettes of the averages of the configuration `c^{(m+1)}_X`, within `2 a_j` of `D_j`.

(ii) `c^{(m+1)}_X` is critical for the sequence of the stage `m`, and `lem:two-minimisers`(ii)
compares it with `c^{(m)}_X`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_stepAverage_realStageStep`: `M(V'_j) = V_{j+1}` on
  `𝖼(D_j)`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.dataPlaqField_realStageStep_apply`: the data on the
  plaquettes at the bonds off `𝖻(D_j)`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.isRegularData_realStageStep_max`: the step of (i).
* `CoreLean.WilsonLoop.Label.IsSmallOld.abs_plaqDev_realStageStep_sub_le`: the step of (ii).

## References

* Core, `lem:label-data-real`, `def:label-data`(iii), `eq:label-data`, `lem:stage-coordinates`(i),
  `thm:fluctuation-coordinates`(i), `prop:regular-averages`(ii), `lem:two-minimisers`(ii),
  `prop:comparison`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.IsSmallOld

open GaugeGroup SupportField Cubes Blocks

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n}

/-! ### The averages of the data of a stage -/

variable [NeZero N] {r : ℝ}

/-- **The averages of the data of the stage `m` on `𝖼(D_j)` are the data of the stage `m + 1`**
(Core, the proof of `lem:label-data-real`(i), `thm:fluctuation-coordinates`(i)).  There is `c > 0`,
depending on `G`, `r_G` and `L` only, with the following property.  Let `thm:minimiser` hold at the
numbers of the tests, let `V` be data with values in `G` which are regular on `X` for `𝒮^X_{m+1}`
with a constant `0 ≤ a ≤ a^v_1`, `B₃a ≤ c`, and let `‖B‖_∞ ≤ c`.  Then `M(V'_j) = V_{j+1}` on
`𝖼(D_j)`, `j = h + m`, for the data `V'` of `eq:label-data`. -/
theorem exists_stepAverage_realStageStep (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {hG : G.LieInput} {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem}
      {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
      (hL : 28 ≤ C.L) {m : ℕ} (hm : P.oldOrder n + m < n) {V : Data G C.toScales} {a : ℝ},
      0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ c →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) ((C.pi n ℓ.ord_le).unionSites X)
        V a →
      ∀ {B : (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).starBonds →
        LieSpace 𝔫.cubeTest.hG}, ‖lieForm 𝔫.cubeTest.hG _ B‖ ≤ c →
      ∀ b ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm,
        stepAverage C.toScales 𝔫.cubeTest.hr (P.oldOrder n + m) (hm.trans_le ℓ.ord_le)
          (hX.realStageStep hL 𝔫 m hm B V (P.oldOrder n + m)) b.1 b.2 =
            V (P.oldOrder n + m + 1) b.1 b.2 := by
  obtain ⟨β, hβ, hset⟩ := exists_isCoordinateSetting_localReferenceField hr L
  by_cases hL0 : 0 < L
  swap
  · exact ⟨1, one_pos, fun hS ↦ absurd (hS.L_eq ▸ Scales.L_pos _) hL0⟩
  have ha₈ := coordinateRadius_pos hr.pos hL0
  refine ⟨min β (coordinateRadius r L), by positivity, ?_⟩
  intro hG K eMc C 𝔫 hS n ℓ P X hX hL m hm V a ha haK hac hV B hB b hb
  have hsetting := hset hS hX hL hm ha haK (hac.trans (min_le_left _ _)) hV
  have hB := hB.trans (min_le_right _ _)
  have hk := hm.trans_le ℓ.ord_le
  have H := hS.minimiserHyp_stageLocalSeq hX hL (m + 1)
  have hU := (localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL ha haK hV).2
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  have hpart := hX.isPartOfStep_stageLocalSeq hL 𝔫 hm
  set ref := (hX.localReferenceField hL 𝔫 m hm V).cast (ℓ.cellNum_eq_of_lt hm)
  have hfam : IsReferenceFamily 𝔫.cubeTest.hr _
      ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm))
      {coarseAverage 𝔫.cubeTest.hr (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm) ref}
      fun _ ↦ ref :=
    ⟨measurableSet_singleton _, continuousOn_const, fun _ _ ↦ hsetting,
      fun _ hW ↦ (Set.mem_singleton_iff.1 hW).symm⟩
  have hc := congrFun (coarseAverage_glue_fluctCoord C.odd_L (C.three_le_cellNum_succ hk) hfam
    (mul_coordinateRadius_le hr.pos C.L_pos) (Set.mem_singleton _) hB) ⟨b, hb⟩
  have hbΓ := hpart.coarse_subset hb
  have hcells := H.hasCollar.bondCells_subset H.two_mul_L_le hk (by omega) le_rfl
    (hpart.coarse_subset_coarse hb)
  have hV' := hU _ hk b hbΓ (hcells (C.centre_mem_bondCells_left hk b))
    (hcells (C.centre_mem_bondCells_right hk b))
  rw [fieldAverage_succ_eq_stepAverage] at hV'
  rw [← hV']
  refine Eq.trans ?_ hc
  simp only [stepAverage, coarseAverage, realStageStep, cast_stageFieldData_self, ref]

/-! ### The data on the plaquettes of a stage -/

section Plaquettes

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

omit [CompactSpace G.carrier] [NeZero N] in
include hX hL in
/-- **The points within `2 a_{j+1}` of `D_j` lie in `Ω_{j+1}(X)`**, `h ≤ j < n` (Core,
`lem:preparatory-geometry`(iv)): `D_j ⊆ W_j^{∼8}`, and `W_j^{∼9} ⊆ Ω_{j+1}(X)`. -/
theorem mem_minimalDomain_of_dinf_le {j : ℕ} (hhj : P.oldOrder n ≤ j) (hjn : j < n)
    {x w : Site C.size} (hw : w ∈ ℓ.stageDomain P X j) (hxw : dinf x w ≤ 2 * C.L ^ (j + 1)) :
    x ∈ minimalDomain C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
      ((C.pi n ℓ.ord_le).unionSites X) (j + 1) := by
  refine hX.oldNbhd_subset_minimalDomain le_rfl hL 𝔫.M₁_le 𝔫.eMc_add_two_le hhj hjn le_rfl ?_
  by_contra h
  have h₁ := distGE_oldNbhd (ℓ := ℓ) (X := X) hjn 8 1 w (hX.stageDomain_subset_oldNbhd j hw) x
    (mem_compl.2 h)
  have h₂ := C.two_mul_pow_le_M_mul_R_mul_pow (j + 1) (j + 1)
  have h₃ := pow_pos C.L_pos (j + 1)
  rw [dinf_comm] at hxw
  omega

variable {m : ℕ} (hm : P.oldOrder n + m < n)
  {B : (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).starBonds → LieSpace 𝔫.cubeTest.hG}
  {V : Data G C.toScales}

omit [NeZero N] in
/-- The step from `m + 1` to `m` keeps the field of the scale `j` off `𝖻(D_j)` (Core,
`eq:label-data`). -/
theorem realStageStep_self_apply_of_notMem {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∉ ℓ.stageFineBonds P X (P.oldOrder n + m) hm) :
    hX.realStageStep hL 𝔫 m hm B V (P.oldOrder n + m) b.1 b.2 =
      V (P.oldOrder n + m) b.1 b.2 :=
  stageFieldData_apply_of_notMem fun h ↦ hb <| by
    rw [hX.fine_stageCoordinateSets] at h
    exact (mem_map' _).1 h

omit [NeZero N] in
/-- **The data on the plaquettes of the stages `m` and `m + 1` are the same off `𝖻(D_j)`** (Core,
the proof of `lem:label-data-real`(i)), `j = h + m`: let the averages of the data `V'` of the stage
`m` on `𝖼(D_j)` be the data `V` of the stage `m + 1` (`exists_stepAverage_realStageStep`).  Then at
a bond which is not in `𝖻(D_j)` the datum of `V'` on the plaquettes of `𝒮^X_m` is that of `V` on the
plaquettes of `𝒮^X_{m+1}`.  The two sequences differ in the scale `j + 1` only.  There a bond with
an end in `D_j` has the datum `V_{j+1}` for `𝒮^X_{m+1}` and `M(V'_j)` for `𝒮^X_m`, and the average
at a bond with no end in `D_j` does not read `𝖻(D_j)`. -/
theorem dataPlaqField_realStageStep_apply
    (havg : ∀ b ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm,
      stepAverage C.toScales 𝔫.cubeTest.hr (P.oldOrder n + m) (hm.trans_le ℓ.ord_le)
        (hX.realStageStep hL 𝔫 m hm B V (P.oldOrder n + m)) b.1 b.2 =
          V (P.oldOrder n + m + 1) b.1 b.2)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : (⟨i, b⟩ : C.toScales.Bond) ∉ ℓ.stageVariableBonds P X (P.oldOrder n + m) hm) :
    dataPlaqField 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (hX.realStageStep hL 𝔫 m hm B V) i hi
        b.1 b.2 =
      dataPlaqField 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) V i hi b.1 b.2 := by
  have hk := hm.trans_le ℓ.ord_le
  have hne {i' : ℕ} (h : i' ≠ P.oldOrder n + m) : hX.realStageStep hL 𝔫 m hm B V i' = V i' :=
    stageFieldData_of_ne h
  have hself : hX.realStageStep hL 𝔫 m hm B V i b.1 b.2 = V i b.1 b.2 := by
    rcases eq_or_ne i (P.oldOrder n + m) with rfl | h
    · exact hX.realStageStep_self_apply_of_notMem hL 𝔫 hm (mt mk_mem_stageVariableBonds.2 hb)
    · rw [hne h]
  obtain _ | i := i
  · exact hself
  rcases ne_or_eq i (P.oldOrder n + m) with hij | rfl
  · -- the domains of the scale `i + 1` and the data of the scale `i` are the same
    have hΩ : (hX.stageLocalSeq hL 𝔫 m).Ω (i + 1) = (hX.stageLocalSeq hL 𝔫 (m + 1)).Ω (i + 1) := by
      simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω]
      rw [stageΩ_succ_of_ne (by omega)]
    simp only [dataPlaqField, hne hij, hself, hΩ]
  -- the scale `j + 1`
  have hΩ : (hX.stageLocalSeq hL 𝔫 (m + 1)).Ω (P.oldOrder n + m + 1) =
      (hX.stageLocalSeq hL 𝔫 m).Ω (P.oldOrder n + m + 1) ∪
        ℓ.stageDomain P X (P.oldOrder n + m) := by
    simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω, minimalΩ_of_le hm]
    rw [stageΩ_succ_self, stageΩ_of_gt (Nat.lt_succ_self _), hX.reducedΩ_eq_union_stageDomain,
      union_inter_distrib_right, inter_eq_left.2 (hX.stageDomain_subset_minimalDomain hL 𝔫.M₁_le
        𝔫.eMc_add_two_le (Nat.le_add_right _ _) hm)]
  by_cases h₀ : (C.cells (P.oldOrder n + m + 1) hi).centre b.2 ∈
        (hX.stageLocalSeq hL 𝔫 m).Ω (P.oldOrder n + m + 1) ∨
      (C.cells (P.oldOrder n + m + 1) hi).centre (b.2 + unit _ b.1) ∈
        (hX.stageLocalSeq hL 𝔫 m).Ω (P.oldOrder n + m + 1)
  · rw [dataPlaqField_apply_of_mem _ _ _ hi h₀, hself, dataPlaqField_apply_of_mem _ _ _ hi
      (h₀.imp (hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m _ ·)
        (hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m _ ·))]
  rw [dataPlaqField_succ_apply_of_not_mem _ _ _ hi h₀]
  by_cases hD : b ∈ C.bondsMeeting (P.oldOrder n + m + 1) hi (ℓ.stageDomain P X (P.oldOrder n + m))
  · -- a bond of `𝖼(D_j)`
    have hbc : b ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm := by
      refine mem_stageCoarseBonds.2 ⟨hD, fun h ↦ h₀ ?_⟩
      have hd := (C.cells (P.oldOrder n + m + 1) hi).dinf_centre_add_unit_le b.2 b.1
      have hd' : dinf ((C.cells (P.oldOrder n + m + 1) hi).centre b.2)
          ((C.cells (P.oldOrder n + m + 1) hi).centre (b.2 + unit _ b.1)) ≤
            2 * C.L ^ (P.oldOrder n + m + 1) := hd.trans (Nat.le_mul_of_pos_left _ two_pos)
      have hnear {x w : Site C.size} (hx : x ∈ ℓ.Ω (P.oldOrder n + m + 1))
          (hw : w ∈ ℓ.stageDomain P X (P.oldOrder n + m))
          (hxw : dinf x w ≤ 2 * C.L ^ (P.oldOrder n + m + 1)) :
          x ∈ (hX.stageLocalSeq hL 𝔫 m).Ω (P.oldOrder n + m + 1) := by
        simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω, minimalΩ_of_le hm]
        rw [stageΩ_of_gt (Nat.lt_succ_self _)]
        exact mem_inter.2 ⟨hx, hX.mem_minimalDomain_of_dinf_le hL 𝔫 (Nat.le_add_right _ _) hm hw
          hxw⟩
      have hself (x : Site C.size) : dinf x x ≤ 2 * C.L ^ (P.oldOrder n + m + 1) :=
        (dinf_self x).trans_le (Nat.zero_le _)
      rcases Scales.mem_bondsMeeting.1 h with hx | hx <;>
        rcases Scales.mem_bondsMeeting.1 hD with hw | hw
      · exact .inl (hnear hx hw (hself _))
      · exact .inl (hnear hx hw hd')
      · exact .inr (hnear hx hw ((dinf_comm _ _).trans_le hd'))
      · exact .inr (hnear hx hw (hself _))
    rw [dataPlaqField_apply_of_mem _ _ _ hi ((Scales.mem_bondsMeeting.1 hD).imp
      (hΩ ▸ mem_union_right _ ·) (hΩ ▸ mem_union_right _ ·))]
    exact havg b hbc
  · -- the average does not read `𝖻(D_j)`
    rw [dataPlaqField_succ_apply_of_not_mem _ _ _ hi ?_]
    · refine stepAverage_apply_congr_of_notMem_bondsMeeting 𝔫.cubeTest.hr hi
        ((hX.isUnion_stageDomain hm).of_dvd (C.cells_side_dvd_pi hk)) (fun c hc ↦ ?_) hD
      exact hX.realStageStep_self_apply_of_notMem hL 𝔫 hm fun h ↦ hc (mem_stageFineBonds.1 h).1
    · rw [hΩ, mem_union, mem_union]
      rw [Scales.mem_bondsMeeting] at hD
      tauto

omit [CompactSpace G.carrier] [NeZero N] hm in
/-- Every corner of a plaquette is an end of one of its bonds. -/
theorem _root_.CoreLean.WilsonLoop.exists_mem_bondsIn_plaqCorners {n : ℕ} [NeZero n] {y : Site n}
    {μ ν : Fin 4} {q : Site n} (hq : q ∈ plaqCorners y μ ν) :
    ∃ b ∈ bondsIn (plaqCorners y μ ν), q = b.2 ∨ q = b.2 + unit _ b.1 := by
  simp only [plaqCorners, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨(μ, q), mem_bondsIn.2 (by simp [plaqCorners]), .inl rfl⟩
  · exact ⟨(μ, y), mem_bondsIn.2 (by simp [plaqCorners]), .inr rfl⟩
  · exact ⟨(ν, y), mem_bondsIn.2 (by simp [plaqCorners]), .inr rfl⟩
  · exact ⟨(ν, y + unit _ μ), mem_bondsIn.2 (by simp [plaqCorners]), .inr rfl⟩

omit [CompactSpace G.carrier] [NeZero N] in
/-- **A plaquette of the layer `j` of `𝒮^X_m` with a corner in `D_j` has no corner in `Ω_{j+1}`**,
`j = h + m`: its corners lie in `Ω_{j+1}(X)`. -/
theorem notMem_Ω_of_mem_layerPlaquettes
    {p : Site (C.cellNum (P.oldOrder n + m)) × Fin 4 × Fin 4}
    (hp : p ∈ (hX.stageLocalSeq hL 𝔫 m).layerPlaquettes (P.oldOrder n + m)
      (hm.trans_le ℓ.ord_le).le) {w : Site C.size}
    (hw : w ∈ DomainSeq.plaqCornerSites (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le p)
    (hwD : w ∈ ℓ.stageDomain P X (P.oldOrder n + m)) :
    ∀ x ∈ DomainSeq.plaqCornerSites (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le p,
      x ∉ ℓ.Ω (P.oldOrder n + m + 1) := fun x hx hxΩ ↦ by
  obtain ⟨hlt, -, hno⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  refine hno x hx ?_
  simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω, minimalΩ_of_le hm]
  rw [stageΩ_of_gt (Nat.lt_succ_self _)]
  refine mem_inter.2 ⟨hxΩ, hX.mem_minimalDomain_of_dinf_le hL 𝔫 (Nat.le_add_right _ _) hm hwD ?_⟩
  exact (Scales.dinf_le_two_mul_of_mem_plaqCells hlt.ne (C.plaqCornerSites_subset_plaqCells _ p hx)
    (C.plaqCornerSites_subset_plaqCells _ p hw)).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right C.L_pos (Nat.le_succ _)))

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The plaquettes of the data of the stage `m` without a bond of `𝖻(D_j)` are plaquettes of the
data of the stage `m + 1`** (Core, the proof of `lem:label-data-real`(i)). -/
theorem mem_layerPlaquettes_succ {i : ℕ} {hi : i ≤ C.k} {p : Site (C.cellNum i) × Fin 4 × Fin 4}
    (hp : p ∈ (hX.stageLocalSeq hL 𝔫 m).layerPlaquettes i hi)
    (hpD : ∀ b ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2),
      (⟨i, b⟩ : C.toScales.Bond) ∉ ℓ.stageVariableBonds P X (P.oldOrder n + m) hm) :
    p ∈ (hX.stageLocalSeq hL 𝔫 (m + 1)).layerPlaquettes i hi := by
  obtain ⟨hlt, ⟨x, hx, hxΩ⟩, hno⟩ := (DomainSeq.mem_layerPlaquettes _).1 hp
  refine (DomainSeq.mem_layerPlaquettes _).2
    ⟨hlt, ⟨x, hx, hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m _ hxΩ⟩, fun w hw hwΩ ↦ hno w hw ?_⟩
  simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω] at hwΩ ⊢
  rcases ne_or_eq i (P.oldOrder n + m) with hij | rfl
  · rwa [stageΩ_succ_of_ne (by omega)] at hwΩ
  rw [stageΩ_succ_self, hX.reducedΩ_eq_union_stageDomain, union_inter_distrib_right,
    mem_union] at hwΩ
  rw [stageΩ_of_gt (Nat.lt_succ_self _)]
  refine hwΩ.resolve_right fun hwD ↦ ?_
  have hwD := (mem_inter.1 hwD).1
  have hΩ := hX.notMem_Ω_of_mem_layerPlaquettes hL 𝔫 hm hp hw hwD
  obtain ⟨q, hq, rfl⟩ := DomainSeq.exists_centre_eq_of_mem_plaqCornerSites hw
  obtain ⟨b, hb, hqb⟩ := exists_mem_bondsIn_plaqCorners hq
  refine hpD b hb (mk_mem_stageVariableBonds.2 (mem_stageFineBonds.2 ⟨?_, fun h ↦ ?_⟩))
  · rw [Scales.mem_bondsMeeting]
    rcases hqb with rfl | rfl
    exacts [.inl hwD, .inr hwD]
  · obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
    rcases Scales.mem_bondsMeeting.1 h with h | h
    exacts [hΩ _ (DomainSeq.centre_mem_plaqCornerSites_of_mem hi h₁) h,
      hΩ _ (DomainSeq.centre_mem_plaqCornerSites_of_mem hi h₂) h]

end Plaquettes

/-! ### The two parts of the step -/

section Step

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {m : ℕ}
  {hm : P.oldOrder n + m < n}
  {B : (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
    LieSpace 𝔫.cubeTest.hG}
  {V : Data G C.toScales} {a η : ℝ}

/-- **A plaquette of the data of the stage `m` with a bond of `𝖻(D_j)`** (Core, the proof of
`lem:label-data-real`(i)), `j = h + m`.  Let the data `V'` of `eq:label-data` deviate from the
averages of the minimal configuration for the data `V` of the stage `m + 1` by at most `η`, and let
the plaquettes of this configuration between points of `X \ Ω_{j+1}` within `2 a_j` of `D_j` be at
most `t (a₀/a_j)²`, `0 ≤ t ≤ c₂`.  Then the plaquette is at most `2t + 4η`: that of
`M^j(c^{(m+1)}_X)` is at most `2t` (`prop:regular-averages`(ii)). -/
theorem plaqDev_realStageStep_le_of_mem_stageFineBonds
    (hη : 0 ≤ η) (hdev : (hX.realStageStep hL 𝔫 m hm B V).DeviationOnLayersLe
      (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X) (Data.averages 𝔫.cubeTest.hr
        ((hX.localMinimiser hL 𝔫 (m + 1) V).extend V.background)) η)
    {t : ℝ} (ht : 0 ≤ t) (htc : t ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L)
    (hq : ∀ q ∈ plaquettesIn (ℓ.cascadeLayer P X (P.oldOrder n + m)),
      (∀ x ∈ plaqCorners q.1 q.2.1 q.2.2,
        ∃ w ∈ ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m),
          dinf x w ≤ 2 * C.L ^ (P.oldOrder n + m)) →
      (plaqDev ((hX.localMinimiser hL 𝔫 (m + 1) V).extend 1) q : ℝ) ≤
        t * (C.spacing 0 / C.spacing (P.oldOrder n + m)) ^ 2)
    {p : Site (C.cellNum (P.oldOrder n + m)) × Fin 4 × Fin 4}
    (hp : p ∈ (hX.stageLocalSeq hL 𝔫 m).layerPlaquettes (P.oldOrder n + m)
      (hm.trans_le ℓ.ord_le).le) {b₀ : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb₀ : b₀ ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2))
    (hb₁ : b₀ ∈ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m) hm) :
    (plaqDev (dataPlaqField 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m)
      (hX.realStageStep hL 𝔫 m hm B V) (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le) p : ℝ) ≤
        2 * t + 4 * η := by
  have hlt := ((DomainSeq.mem_layerPlaquettes _).1 hp).1
  obtain ⟨w, hw, hwD⟩ : ∃ w ∈ DomainSeq.plaqCornerSites (P.oldOrder n + m)
      (hm.trans_le ℓ.ord_le).le p, w ∈ ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m) := by
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb₀
    rcases Scales.mem_bondsMeeting.1 (mem_stageFineBonds.1 hb₁).1 with h | h
    · exact ⟨_, DomainSeq.centre_mem_plaqCornerSites_of_mem (hm.trans_le ℓ.ord_le).le h₁, h⟩
    · exact ⟨_, DomainSeq.centre_mem_plaqCornerSites_of_mem (hm.trans_le ℓ.ord_le).le h₂, h⟩
  obtain ⟨hcells, hnear⟩ := hX.plaqCells_subset_cascadeLayer_of_notMem hL hm hlt.ne
    (hX.notMem_Ω_of_mem_layerPlaquettes hL 𝔫 hm hp hw hwD) hb₀ hb₁
  have hcX : ℓ.cascadeLayer P X (P.oldOrder n + m) ⊆ (C.pi n ℓ.ord_le).unionSites X :=
    sdiff_subset.trans sdiff_subset
  -- the plaquette of the averages
  have hsc : 0 ≤ t * (C.spacing 0 / C.spacing (P.oldOrder n + m)) ^ 2 :=
    mul_nonneg ht (sq_nonneg _)
  have hfine (x : Site C.size) (μ ρ : Fin 4)
      (hx : plaqCorners x μ ρ ⊆ C.plaqCells (hm.trans_le ℓ.ord_le).le p) :
      (plaqDev ((hX.localMinimiser hL 𝔫 (m + 1) V).extend V.background) (x, μ, ρ) : ℝ) ≤
        t * (C.spacing 0 / C.spacing (P.oldOrder n + m)) ^ 2 := by
    refine plaqDev_le_of_forall_mem_plaquettesIn hsc (fun q hq' ↦ ?_) hx
    rw [plaqDev_extend_congr _ 1 _ (plaquettesIn_mono (hcells.trans hcX) hq')]
    exact hq q (plaquettesIn_mono hcells hq') fun x hx ↦ hnear x ((mem_plaquettesIn.1 hq').2 hx)
  have hav := plaqDev_fieldAverage_le_two_mul_of_cells C.toScales 𝔫.cubeTest.hr
    (hm.trans_le ℓ.ord_le).le (C.isUnion_plaqCells (hm.trans_le ℓ.ord_le).le p) le_rfl ht htc
    hfine p (C.plaqCornerSites_subset_plaqCells (hm.trans_le ℓ.ord_le).le p)
  have hbd : ∀ b ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2),
      bondDeviation (dataPlaqField 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m)
        (hX.realStageStep hL 𝔫 m hm B V) (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le)
        (fieldAverage C.toScales 𝔫.cubeTest.hr (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le
          ((hX.localMinimiser hL 𝔫 (m + 1) V).extend V.background)) b ≤ ENNReal.ofReal η := by
    intro b hb
    obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
    have h₁ := hcells (Scales.centre_mem_plaqCells hb₁)
    have h₂ := hcells (Scales.centre_mem_plaqCells hb₂)
    have hbΓ := (hX.mem_layerBonds_of_mem_bondsWithin hL 𝔫 hm sdiff_subset
      (hX.cascadeLayer_subset_reducedΩ (Nat.le_add_right _ _))
      (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩)).2
    rw [bondDeviation_congr (dataPlaqField_apply_of_mem _ _ _ (hm.trans_le ℓ.ord_le).le
      ((DomainSeq.mem_layerBonds _).1 hbΓ).1)
      (congrFun₂ (Data.averages_apply_of_le _ _ (hm.trans_le ℓ.ord_le).le) _ _).symm]
    exact hdev _ (hm.trans_le ℓ.ord_le).le b hbΓ (hcX h₁) (hcX h₂)
  have key := GField.plaqDev_le_add_of_bondDeviation_le hη hbd
  linarith

/-- **One step of the data of the label at a real pair, regular with a constant which does not
grow** (Core, `lem:label-data-real`(i), from `m + 1` to `m`), `j = h + m`.  Let the data `V` of the
stage `m + 1` be regular on `X` for `𝒮^X_{m+1}` with the constant `a`, let the data `V'` of
`eq:label-data` of the stage `m` have the averages `V_{j+1}` on `𝖼(D_j)`
(`exists_stepAverage_realStageStep`) and deviate from the averages of the minimal configuration for
`V` by at most `η` (`exists_deviationOnLayersLe_realStageStep`), and let the plaquettes of this
configuration between points of `X \ Ω_{j+1}` within `2 a_j` of `D_j` be at most `t (a₀/a_j)²`,
`0 ≤ t ≤ c₂`.  Then `V'` is regular on `X` for `𝒮^X_m` with the constant `max {a, 2t + 4η}`.

The plaquettes without a bond of `𝖻(D_j)` have the data of the stage `m + 1`.  The others are within
`4η` of plaquettes of `M^j(c^{(m+1)}_X)`, which are at most `2t` (`prop:regular-averages`(ii)). -/
theorem isRegularData_realStageStep_max
    (hV : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1))
      ((C.pi n ℓ.ord_le).unionSites X) V a)
    (havg : ∀ b ∈ ℓ.stageCoarseBonds P.toOperationParams X (P.oldOrder n + m) hm,
      stepAverage C.toScales 𝔫.cubeTest.hr (P.oldOrder n + m) (hm.trans_le ℓ.ord_le)
        (hX.realStageStep hL 𝔫 m hm B V (P.oldOrder n + m)) b.1 b.2 =
          V (P.oldOrder n + m + 1) b.1 b.2)
    (hη : 0 ≤ η) (hdev : (hX.realStageStep hL 𝔫 m hm B V).DeviationOnLayersLe
      (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X) (Data.averages 𝔫.cubeTest.hr
        ((hX.localMinimiser hL 𝔫 (m + 1) V).extend V.background)) η)
    {t : ℝ} (ht : 0 ≤ t) (htc : t ≤ regAvgSmallConst G 𝔫.cubeTest.r C.L)
    (hq : ∀ q ∈ plaquettesIn (ℓ.cascadeLayer P X (P.oldOrder n + m)),
      (∀ x ∈ plaqCorners q.1 q.2.1 q.2.2,
        ∃ w ∈ ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m),
          dinf x w ≤ 2 * C.L ^ (P.oldOrder n + m)) →
      (plaqDev ((hX.localMinimiser hL 𝔫 (m + 1) V).extend 1) q : ℝ) ≤
        t * (C.spacing 0 / C.spacing (P.oldOrder n + m)) ^ 2) :
    IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
      (hX.realStageStep hL 𝔫 m hm B V) (max a (2 * t + 4 * η)) := by
  intro i hi p hp hpX
  by_cases hpD : ∀ b ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2),
      (⟨i, b⟩ : C.toScales.Bond) ∉ ℓ.stageVariableBonds P.toOperationParams X (P.oldOrder n + m) hm
  · -- the data of the stage `m + 1`
    rw [plaqDev_congr (V' := dataPlaqField 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) V i hi)
      fun b hb ↦ congrArg Subtype.val
        (hX.dataPlaqField_realStageStep_apply hL 𝔫 hm havg hi (hpD b hb))]
    exact (hV i hi p (hX.mem_layerPlaquettes_succ hL 𝔫 hm hp hpD) hpX).trans (le_max_left _ _)
  · -- a plaquette near `D_j`
    push Not at hpD
    obtain ⟨b₀, hb₀, b₁, hb₁, ⟨⟩⟩ := hpD
    exact (plaqDev_realStageStep_le_of_mem_stageFineBonds hη hdev ht htc hq hp hb₀ hb₁).trans
      (le_max_right _ _)

/-- **The plaquettes of the configurations of two successive stages** (Core,
`lem:label-data-real`(ii), from `m + 1` to `m`).  Let `thm:minimiser` hold at the numbers of the
tests and `lem:two-minimisers`(ii) at `Kd`, `Q`.  Let the data `V` of the stage `m + 1` and the data
`V'` of `eq:label-data` of the stage `m` be regular on `X` for `𝒮^X_{m+1}` and `𝒮^X_m` with a
constant `0 ≤ a ≤ a^v_1`, with `α = B₃a` as in `eq:operation-class`, and let `V'` deviate from the
averages of the minimal configuration for `V` by at most `η ≤ r_G`
(`exists_deviationOnLayersLe_realStageStep`), `(π/2) η ≤ 8 C_s B₃ a_∘`.  Then at a plaquette `p` of
`X` with its corners in cells of the layers of indices at least `i` of `𝒮^X_m` the minimal
configurations of the two stages have

`| |c^{(m)}(∂p) - 1| - |c^{(m+1)}(∂p) - 1| | ≤ 10 C_c (π/2) η (a₀/a_i)²`.

Both are critical for `𝒮^X_m` (`prop:comparison`(i)), and their data on its layers differ by
`e^{iB'}`, `‖B'‖_∞ ≤ (π/2) η`.  The Core has `B' = 0` off `𝖻(D_j)`, but does not use the decay. -/
theorem abs_plaqDev_realStageStep_sub_le {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
    {K : MinimiserConstants G r L} {eMc : ℕ} {Kd : BackgroundFieldNumbers}
    {Q : LocalisedBackgroundConstants} (hK : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (ha : 0 ≤ a) (haK : a ≤ K.a₁v)
    (hα : K.IsOperationClass Kd eMc (K.B₃ * a))
    (hV : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1))
      ((C.pi n ℓ.ord_le).unionSites X) V a)
    (hV' : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
      (hX.realStageStep hL 𝔫 m hm B V) a)
    (hη : 0 ≤ η) (hηr : η ≤ r) (hηQ : Real.pi / 2 * η ≤ 8 * Q.Cs * K.B₃ * Q.aCirc)
    (hdev : (hX.realStageStep hL 𝔫 m hm B V).DeviationOnLayersLe
      (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X) (Data.averages 𝔫.cubeTest.hr
        ((hX.localMinimiser hL 𝔫 (m + 1) V).extend V.background)) η)
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X))
    {i : ℕ} (hi : ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2,
      i ≤ (hX.stageLocalSeq hL 𝔫 m).toDomSeq.sc z) :
    |(plaqDev ((hX.localMinimiser hL 𝔫 m (hX.realStageStep hL 𝔫 m hm B V)).extend 1) p : ℝ) -
        plaqDev ((hX.localMinimiser hL 𝔫 (m + 1) V).extend 1) p| ≤
      10 * Q.Cc * (Real.pi / 2 * η) * (C.spacing 0 / C.spacing i) ^ 2 := by
  have H := hS.minimiserHyp_stageLocalSeq hX hL m
  have H' := hS.minimiserHyp_stageLocalSeq hX hL (m + 1)
  have hU := localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL ha haK hV
  have hU' := localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL ha haK hV'
  have hcr := (isCritical_localMinimiser (hX := hX) (hL := hL) hS haK hV).1
  have hcr' := (isCritical_localMinimiser (hX := hX) (hL := hL) hS haK hV').1
  have hΩ := hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m
  have hcr := IsCritical.restrict_averages_of_Ω_subset (W₁ := (C.pi n ℓ.ord_le).unionSites X)
    (U := (hX.localMinimiser hL 𝔫 (m + 1) V).extend V.background) hΩ H'.two_mul_L_le H.two_mul_L_le
    H'.hasCollar H.hasCollar Subset.rfl
      ((restrict_extend V.background (hX.localMinimiser hL 𝔫 (m + 1) V)).symm ▸ hcr)
  rw [restrict_extend] at hcr
  have hmem : hX.localMinimiser hL 𝔫 (m + 1) V ∈ regularFields (hX.stageLocalSeq hL 𝔫 m)
      ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG (K.B₃ * a) :=
    DomainSeq.regularFields_subset_of_Ω_subset _ _ hΩ _ _ _ hU.1
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  have havg := isRegularData_averages_extend_of_mem_regularFields 𝔫.cubeTest.hr
    (hX.stageLocalSeq hL 𝔫 m) H.two_mul_L_le H.hasCollar (hX.stageLocalSeq hL 𝔫 (m + 1))
    hΩ subset_rfl 𝔫.cubeTest.hG hα.nonneg hα.le_regAvgSmallConst hU.1 V.background
  obtain ⟨B', hEq, hB'⟩ := hdev.exists_eqOnLayers_expMul 𝔫.cubeTest.hr 𝔫.cubeTest.hG
    hη hηr
  rw [hS.a₀v_eq] at hcr hcr'
  have hset : K.IsTwoMinimisersSetting 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc Kd (hS.stageSupport hX hL m)
      (Data.averages 𝔫.cubeTest.hr ((hX.localMinimiser hL 𝔫 (m + 1) V).extend V.background))
      (hX.realStageStep hL 𝔫 m hm B V) (hX.localMinimiser hL 𝔫 (m + 1) V)
      (hX.localMinimiser hL 𝔫 m (hX.realStageStep hL 𝔫 m hm B V)) B' (fun _ ↦ ∅)
      (Real.pi / 2 * η) 0 :=
    { fits := hS.fits hS.eMc_eq.ge (by norm_num) _
      eMc_le := hS.eMc_eq.ge
      twentySeven_le := le_rfl
      isCritical_left := hcr
      isCritical_right := hcr'
      isRegularData := havg.mono hα.le_εStar
      b₁_nonneg := by positivity
      b₂_nonneg := le_rfl
      eqOnLayers := hEq
      norm_le_of_notMem := fun i _ b _ _ ↦ hB' i b
      norm_le_of_mem := fun _ _ _ _ h ↦ absurd h (Set.notMem_empty _) }
  have key := hK.abs_plaqDev_sub_le hset ((add_zero _).trans_le hηQ) hα hmem hU'.1 hp hi (d := 0)
    (fun _ _ _ _ _ _ h ↦ absurd h (Set.notMem_empty _)) 1 1
  rw [abs_sub_comm]
  simpa using key

end Step

end CoreLean.WilsonLoop.Label.IsSmallOld
