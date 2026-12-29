module

public import CoreLean.WilsonLoop.Core.LabelDataStep

/-!
# The averages of the first configuration of the label

At a real pair the data `𝖵^{(m)}_X` of `def:label-data` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) come from those of the stage `m + 1` by a step which
keeps the averages: `M(V'_j) = V_{j+1}` on `𝖼(D_j)`, `j = h + m`
(`thm:fluctuation-coordinates`(i)).  So a gauge field with the data of the stage `m` has those of
the stage `m + 1`, and the configuration `c^{(0)}_X` lies in `𝔙_X(𝖵^{(N)}_X)` whatever the
coordinates `B_j` are.  This is the reason for which the first order in the `B_j` of the action of
the label vanishes at `B = 0` (`prop:wilson-local-complex`, Step B, (B1)(i)).

## Main statements

* `CoreLean.WilsonLoop.Data.EqOnLayers.dataPlaqField_eq_fieldAverage`: for a gauge field with given
  data the data on the plaquettes of the layers are its averages.
* `CoreLean.WilsonLoop.Label.IsSmallOld.eqOnLayers_averages_of_realStageStep`: one step.
* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_realLabelConfig_mem_fieldsWithData`: the
  configuration of the stage `m` has the data of every stage `m' ≥ m`.

## References

* Core, `def:label-data`(ii), (iii), `eq:label-data`, `thm:fluctuation-coordinates`(i),
  `def:regular-data`, `def:regular-fields`(ii), `prop:wilson-local-complex`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup SupportField

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **For a gauge field with given data the data on the plaquettes are its averages** (Core,
`def:regular-data`, `def:regular-fields`(ii)): let the averages of `U` be the data `V` on the bonds
of the layers with both ends in `W`.  Then at a bond `b` of `T^{(j)}` with no end in `Ω_{j+1}`,
whose blocks lie in `W`, and which has an end in `Ω_j` or its blocks in `Ω_{j-1}`, the datum which
`def:regular-data` reads is `M^j(U)`. -/
theorem Data.EqOnLayers.dataPlaqField_eq_fieldAverage {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    {D : DomainSeq S e he R} {W : Finset (Site S.size)} {V : Data G S} (hr : G.IsLogRadius r)
    {U : GField G S.size} (h : V.EqOnLayers D W (Data.averages hr U)) {j : ℕ} (hj : j ≤ S.k)
    {b : Fin 4 × Site (S.cellNum j)} (hbW : S.bondCells hj b ⊆ W)
    (hb : b ∉ S.bondsMeeting j hj (D.Ω (j + 1)))
    (hbΩ : b ∈ S.bondsMeeting j hj (D.Ω j) ∨ S.bondCells hj b ⊆ D.Ω (j - 1)) :
    dataPlaqField hr D V j hj b.1 b.2 = fieldAverage S hr j hj U b.1 b.2 := by
  rw [Scales.mem_bondsMeeting, not_or] at hb
  by_cases hb₀ : (S.cells j hj).centre b.2 ∈ D.Ω j ∨
      (S.cells j hj).centre (b.2 + unit _ b.1) ∈ D.Ω j
  · rw [dataPlaqField_apply_of_mem hr D V hj hb₀, h.layer j hj b (D.mem_layerBonds.2 ⟨hb₀, hb⟩)
      (hbW (S.centre_mem_bondCells_left hj b)) (hbW (S.centre_mem_bondCells_right hj b)),
      Data.averages_apply_of_le hr U hj]
  obtain _ | i := j
  · exact absurd (Or.inl (by rw [D.Ω_zero]; exact mem_univ _)) hb₀
  have hcells := hbΩ.resolve_left (mt Scales.mem_bondsMeeting.1 hb₀)
  rw [← dataPlaqField_averages hr D U hj]
  refine dataPlaqField_succ_apply_congr_of_notMem hr D hj (S.isUnion_bondCells hj b) hb₀
    (S.centre_mem_bondCells_left hj b) (S.centre_mem_bondCells_right hj b) fun c hc ↦ ?_
  obtain ⟨hc₁, hc₂⟩ := mem_bondsIn.1 hc
  rw [CubeGrid.mem_pointsIn] at hc₁ hc₂
  -- the cells of the ends of `c` are among the two blocks of `b`, which do not meet `Ω_{i+1}`
  have hno {x : Site S.size} (hx : x ∈ S.bondCells hj b) : x ∉ D.Ω (i + 1) := fun hxΩ ↦ by
    have hx₀ : (S.cells (i + 1) hj).centre ((S.cells (i + 1) hj).cubeOf x) ∈ D.Ω (i + 1) :=
      ((D.isUnion_cells hj).centre_mem_iff _).2 (D.isUnion_cells hj x hxΩ)
    exact hb₀ ((Scales.mem_bondCells.1 hx).imp
      (fun hx' ↦ (congrArg (fun y ↦ (S.cells (i + 1) hj).centre y ∈ D.Ω (i + 1)) hx').mp hx₀)
      fun hx' ↦ (congrArg (fun y ↦ (S.cells (i + 1) hj).centre y ∈ D.Ω (i + 1)) hx').mp hx₀)
  exact congrArg Subtype.val (h.layer i (by omega) c
    (D.mem_layerBonds.2 ⟨.inl (hcells hc₁), hno hc₁, hno hc₂⟩) (hbW hc₁) (hbW hc₂))

namespace Label.IsSmallOld

variable [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

omit [NeZero N] in
/-- **A field with the data of the stage `m` has those of the stage `m + 1`** (Core,
`def:label-data`(iii), `thm:fluctuation-coordinates`(i)), `j = h + m`: let the averages of the data
`V'` of the stage `m` on `𝖼(D_j)` be the data `V` of the stage `m + 1`
(`exists_stepAverage_realStageStep`).  If the averages of a gauge field are `V'` on the bonds of the
layers of `𝒮^X_m` with both ends in `W`, they are `V` on those of `𝒮^X_{m+1}`. -/
theorem eqOnLayers_averages_of_realStageStep {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) {m : ℕ} (hm : P.oldOrder n + m < n)
    {B : (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).starBonds → LieSpace 𝔫.cubeTest.hG}
    {V : Data G C.toScales} {W : Finset (Site C.size)}
    (hRM : 2 * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc)
    (hW : (hX.stageLocalSeq hL 𝔫 (m + 1)).ContainsLayerBlocks W)
    (havg : ∀ b ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm,
      stepAverage C.toScales 𝔫.cubeTest.hr (P.oldOrder n + m) (hm.trans_le ℓ.ord_le)
        (hX.realStageStep hL 𝔫 m hm B V (P.oldOrder n + m)) b.1 b.2 =
          V (P.oldOrder n + m + 1) b.1 b.2)
    {U : GField G C.size}
    (hU : (hX.realStageStep hL 𝔫 m hm B V).EqOnLayers (hX.stageLocalSeq hL 𝔫 m) W
      (Data.averages 𝔫.cubeTest.hr U)) :
    V.EqOnLayers (hX.stageLocalSeq hL 𝔫 (m + 1)) W (Data.averages 𝔫.cubeTest.hr U) := by
  refine ⟨fun i hi b hb hb₁ hb₂ ↦ ?_⟩
  have hΩ {i' : ℕ} (h : i' ≠ P.oldOrder n + m + 1) :
      (hX.stageLocalSeq hL 𝔫 (m + 1)).Ω i' = (hX.stageLocalSeq hL 𝔫 m).Ω i' := by
    simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω]
    rw [stageΩ_succ_of_ne h]
  obtain ⟨hbΩ, hbΩ'⟩ := (DomainSeq.mem_layerBonds _).1 hb
  have hbm : b ∈ C.bondsMeeting i hi ((hX.stageLocalSeq hL 𝔫 (m + 1)).Ω i) :=
    Scales.mem_bondsMeeting.2 hbΩ
  have hvar : (⟨i, b⟩ : C.toScales.Bond) ∉ ℓ.stageVariableBonds P X (P.oldOrder n + m) hm := by
    rcases eq_or_ne i (P.oldOrder n + m) with rfl | hij
    · -- a bond of `𝖻(D_j)` meets `D_j`, a part of the domain `Ω_{j+1}` of the stage `m + 1`
      rw [mk_mem_stageVariableBonds, mem_stageFineBonds, Scales.mem_bondsMeeting]
      have hD : ℓ.stageDomain P X (P.oldOrder n + m) ⊆
          (hX.stageLocalSeq hL 𝔫 (m + 1)).Ω (P.oldOrder n + m + 1) := fun x hx ↦ by
        simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω, minimalΩ_of_le hm]
        rw [stageΩ_succ_self, hX.reducedΩ_eq_union_stageDomain]
        exact mem_inter.2 ⟨mem_union_right _ hx, hX.stageDomain_subset_minimalDomain hL 𝔫.M₁_le
          𝔫.eMc_add_two_le (Nat.le_add_right _ _) hm hx⟩
      exact fun h ↦ h.1.elim (hbΩ'.1 <| hD ·) (hbΩ'.2 <| hD ·)
    · exact mk_notMem_stageVariableBonds hij b
  rw [← dataPlaqField_apply_of_mem 𝔫.cubeTest.hr _ V hi hbΩ,
    ← hX.dataPlaqField_realStageStep_apply hL 𝔫 hm havg hi hvar,
    Data.averages_apply_of_le _ _ hi]
  refine hU.dataPlaqField_eq_fieldAverage _ hi (hW i hi b hb hb₁ hb₂) ?_ ?_
  · exact fun h ↦ (Scales.mem_bondsMeeting.1 h).elim
      (hbΩ'.1 <| hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m _ ·)
      (hbΩ'.2 <| hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m _ ·)
  · rcases eq_or_ne i (P.oldOrder n + m + 1) with rfl | hij
    · refine .inr ?_
      rw [← hΩ (by omega : P.oldOrder n + m + 1 - 1 ≠ P.oldOrder n + m + 1)]
      exact DomainSeq.bondCells_subset_Ω_pred_of_mem_bondsMeeting _ hRM hi hbm
    · exact .inl (hΩ hij ▸ hbm)

/-- **The configuration of the stage `m` has the data of every later stage** (Core,
`def:label-data`, `thm:fluctuation-coordinates`(i); the reason for `prop:wilson-local-complex`,
Step B, (B1)(i)).  There is `c > 0`, depending on `G`, `r_G` and `L` only, with the following
property.  Let `thm:minimiser` hold at the numbers of the tests, and let `V` be data and `B`
coordinates, `‖B_j‖_∞ ≤ c`, for which the data of every stage are regular on `X` with a constant
`0 ≤ a ≤ a^v_1`, `B₃a ≤ c`.  Then `c^{(m)}_X ∈ 𝔙_X(𝖵^{(m')}_X)` for the sequence `𝒮^X_{m'}`, if
`m ≤ m'` and `h + m' ≤ n`.  For `h + m' = n` the data `𝖵^{(m')}_X = V` do not depend on `B`. -/
theorem exists_realLabelConfig_mem_fieldsWithData (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {hG : G.LieInput} {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem}
      {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
      (hL : 28 ≤ C.L) {V : Data G C.toScales} {B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG} {a : ℝ},
      0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ c →
      (∀ m, P.oldOrder n + m ≤ n → IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m)
        ((C.pi n ℓ.ord_le).unionSites X) (hX.realLabelData hL 𝔫 V B m) a) →
      (∀ m hm, ‖B.toForms m hm‖ ≤ c) → ∀ {m m' : ℕ}, m ≤ m' → P.oldOrder n + m' ≤ n →
        hX.realLabelConfig hL 𝔫 V B m ∈ fieldsWithData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m')
          ((C.pi n ℓ.ord_le).unionSites X) (hX.realLabelData hL 𝔫 V B m') := by
  obtain ⟨c, hc, havg⟩ := exists_stepAverage_realStageStep hr L
  refine ⟨c, hc, ?_⟩
  intro hG K eMc C 𝔫 hS n ℓ P X hX hL V B a ha haK hac hV hB m m' hmm' hm'
  have hblocks (m : ℕ) := (hS.minimiserHyp_stageLocalSeq hX hL m).containsLayerBlocks
  -- membership in `𝔙_X` is the equality of the averages with the data on the layers
  suffices h : (hX.realLabelData hL 𝔫 V B m').EqOnLayers (hX.stageLocalSeq hL 𝔫 m')
      ((C.pi n ℓ.ord_le).unionSites X) (Data.averages 𝔫.cubeTest.hr
        ((hX.realLabelConfig hL 𝔫 V B m).extend 1)) by
    have hU := restrict_mem_fieldsWithData_averages 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m')
      ((C.pi n ℓ.ord_le).unionSites X) ((hX.realLabelConfig hL 𝔫 V B m).extend 1)
    rw [SupportField.restrict_extend] at hU
    exact ((hblocks m').fieldsWithData_congr h).symm ▸ hU
  induction m', hmm' using Nat.le_induction with
  | base =>
    have hU := (localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL ha haK (hV m hm')).2
    refine ⟨fun i hi b hb hb₁ hb₂ ↦ (hU i hi b hb hb₁ hb₂).symm.trans ?_⟩
    rw [Data.averages_apply_of_le _ _ hi]
    exact (hblocks m).fieldAverage_extend_eq 𝔫.cubeTest.hr subset_rfl _ _ _ hb hb₁ hb₂
  | succ m' hmm' ih =>
    have hlt : P.oldOrder n + m' < n := by omega
    have ih := ih (by omega)
    rw [hX.realLabelData_of_lt hL 𝔫 hlt] at ih
    exact hX.eqOnLayers_averages_of_realStageStep hL 𝔫 hlt
      (hS.minimiserHyp_stageLocalSeq hX hL m').two_mul_L_le (hblocks (m' + 1))
      (havg hS hX hL hlt ha haK hac (hV (m' + 1) hm') (hB m' hlt)) ih

end Label.IsSmallOld

end CoreLean.WilsonLoop
