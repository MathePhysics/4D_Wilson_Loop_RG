module

public import CoreLean.WilsonLoop.Core.AxialStraightAverages
public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.CentralBondPlaquettes
public import CoreLean.WilsonLoop.Core.DeviationBlockBounds
public import CoreLean.WilsonLoop.Core.LabelDataOrdersBlocks
public import CoreLean.WilsonLoop.Core.LabelDataOrdersGaugeFixing
public import CoreLean.WilsonLoop.Core.LabelDataRegular
public import CoreLean.WilsonLoop.Core.TorusMovedField

/-!
# The gauge fixing and Jacobian at a real centre

## Main statements

* `exists_isRealNearTrivial_of_bondDeviation_le` gives the gauge on a pair of blocks
  after a small change of the bonds.
* `Label.IsSmallOld.exists_isGaugeFixingCentre_isRealNearTrivial` deduces both centre
  estimates in `cor:label-data-orders`(iii) from the plaquettes of the next stage.

## References

Core `lem:label-data-real`(ii), `eq:label-data`, `prop:regular-averages`(ii),
`lem:axial-smallness`, `prop:unit-linearising`(iv) and `cor:label-data-orders`(iii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- The two-block gauge of `prop:unit-linearising`(iv) for a real field `V` close to a
reference field `U`. Each of the four bonds costs at most `s` in the plaquette estimate. -/
theorem exists_isRealNearTrivial_of_bondDeviation_le (hr : G.IsLogRadius r) {L : ℕ} (hL : Odd L) :
    ∃ β > (0 : ℝ), ∀ {k : ℕ} [NeZero (L * k)], 2 * L + 2 ≤ L * k →
      ∀ (U V : GField G (L * k)) (c : Fin 4 × Site k) {α s : ℝ}, 0 ≤ α → 0 ≤ s →
        α + 4 * s ≤ β → BlockHolonomies.PlaqBoundHS U.toConfig {z | blockPair L c.1 c.2 z} α →
        (∀ b ∈ Form1.bondsIn (blockPair L c.1 c.2), bondDeviation V U b ≤ ENNReal.ofReal s) →
        IsRealNearTrivial L G V.toConfig c (unitNearRadius r L) := by
  obtain ⟨β, hβ, hg⟩ := exists_isNearTrivialWith_of_plaqBoundHS G hr.pos hL
  refine ⟨β, hβ, ?_⟩
  intro k _ hk U V c α s hα hs hβ' hU hV
  have hp : BlockHolonomies.PlaqBoundHS V.toConfig {z | blockPair L c.1 c.2 z} (α + 4 * s) := by
    intro μ ν x hx
    change (plaqDev V (x, μ, ν) : ℝ) ≤ _
    refine (GField.plaqDev_le_add_of_bondDeviation_le hs (fun b hb ↦ hV b ?_)).trans
      (add_le_add_left (hU μ ν x hx) _)
    have h : ∀ z ∈ plaqCorners x μ ν, blockPair L c.1 c.2 z := by
      classical
      have hsub : plaqCorners x μ ν ⊆ univ.filter (blockPair L c.1 c.2) := by
        simp only [plaqCorners_subset_iff, mem_filter, mem_univ, true_and]
        exact hx
      exact fun _ hz ↦ (mem_filter.1 (hsub hz)).2
    exact ⟨h _ (mem_bondsIn.1 hb).1, h _ (mem_bondsIn.1 hb).2⟩
  obtain ⟨u, A, hu, hA, -⟩ := hg hk _ c (fun μ x _ _ ↦ GField.isGField_toConfig V μ x)
    (by positivity) hβ' hp
  exact ⟨u, A, hu, hA⟩

namespace Label.IsSmallOld

variable {L : ℕ} {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r L}
  {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
  {hL : 28 ≤ C.L} {Kd : BackgroundFieldNumbers} {a : ℝ} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}

/-- The continuation chosen at any regular centre has the mean axial gauge and the mean
chains of the stage (`def:label-data`(ii), `lem:label-data-real`(i)). -/
theorem IsRegularCentre.isAxialGauge_meanChains (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports) (ha : a ≤ K.a₁v)
    {m : ℕ} (hm : P.oldOrder n + m ≤ n) :
    (hX.stageLocalSeq hL 𝔫 m).IsAxialGauge
      (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.hr (Z.field m) ∧
      (hX.stageLocalSeq hL 𝔫 m).MeanChains 𝔫.cubeTest.hr (Z.field m) := by
  have H := hS.minimiserHyp_stageLocalSeq hX hL m
  have hΩ := H.hasCollar.Ω_one_subset
  have hV := (hZ.isRegularData m hm).mono (ha.trans hS.a₁v_eq.ge)
  have he := hZ.restrict_field m hm
  rw [realLabelConfig, localMinimiser, H.toMinimiserUniquenessHyp.measurableAxialMinimiser_eq,
    h𝔱.transport_eq] at he
  refine ⟨(DomainSeq.isAxialGauge_congr hΩ (show EqOnBondsIn _
    ((SupportField.restrict _ (Z.field m)).extend
      (hX.realLabelData hL 𝔫 Z.data Z.coord m).background) (Z.field m) from
        fun b hb ↦ SupportField.extend_of_mem _ _ hb)).1 ?_,
    DomainSeq.meanChains_of_restrict_mem_regularFields hΩ H.a₀v_nonneg H.a₀v_le
      (hG := 𝔫.cubeTest.hG) ?_⟩
  · rw [he]
    exact H.isAxialGaugeOn_axialMinimiser _ hV
  · rw [he]
    exact (H.isMinimal_axialMinimiser _ hV).1.1

/-- Once the average is a coordinate setting, the perturbation of the stage data costs
at most `(7/6)(1 + 2 L³ C_ul) ‖B‖` on the layer. Here the setting need only hold at the
stage bonds (`eq:label-data`, `prop:unit-linearising`(ii)). -/
theorem bondDeviation_realStageStep_le_of_isCoordinateSetting
    (hS : 𝔫.MinimiserSetting K hr hG eMc) {m : ℕ} (hm : P.oldOrder n + m < n)
    {V : Data G C.toScales} (ha : 0 ≤ a) (haK : a ≤ K.a₁v)
    (hV : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1))
      ((C.pi n ℓ.ord_le).unionSites X) V a)
    {F : GField G (C.L * C.cellNum (P.oldOrder n + m + 1))}
    (hset : IsCoordinateSetting G 𝔫.cubeTest.r (ℓ.stageCoordinateSets P X _ hm) F.toConfig
      ((hX.localReferenceField hL 𝔫 m hm V).cast (ℓ.cellNum_eq_of_lt hm)).toConfig)
    {B : (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).starBonds → LieSpace 𝔫.cubeTest.hG}
    (hB : (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * ‖lieForm 𝔫.cubeTest.hG _ B‖ ≤
      unitFixedRadius 𝔫.cubeTest.r C.L)
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds _ (hm.trans_le ℓ.ord_le).le)
    (hbX : b ∈ C.bondsWithin _ (hm.trans_le ℓ.ord_le).le ((C.pi n ℓ.ord_le).unionSites X)) :
    bondDeviation (hX.realStageStep hL 𝔫 m hm B V (P.oldOrder n + m))
      (hX.localReferenceField hL 𝔫 m hm V) b ≤
        ENNReal.ofReal (7 / 6 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) *
          ‖lieForm 𝔫.cubeTest.hG _ B‖) := by
  have hj := (hm.trans_le ℓ.ord_le).le
  by_cases hf : b ∈ ℓ.stageFineBonds P X _ hm
  · have hf' : (b.1, b.2.cast (ℓ.cellNum_eq_of_lt hm)) ∈ (ℓ.stageCoordinateSets P X _ hm).fine := by
      rw [hX.fine_stageCoordinateSets]
      exact mem_map_of_mem _ hf
    have hform := hset.norm_lieForm_linearisedField_le_mul 𝔫.cubeTest.hr C.odd_L
      (le_trans (by decide : 2 ≤ 3) (C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le))) hB
    refine (bondDeviation_le_of_apply_eq_expChart_mul (g := 1) (X := linearisedField
      𝔫.cubeTest.hG 𝔫.cubeTest.r C.L _ ((hX.localReferenceField hL 𝔫 m hm V).cast
        (ℓ.cellNum_eq_of_lt hm)).toConfig B ⟨_, hf'⟩) ?_).trans ?_
    · rw [one_smul, realStageStep, stageFieldData_apply_of_mem hf', fluctCoord_apply,
        GField.cast_apply_cast]
    · rw [abs_one, one_mul]
      exact ENNReal.ofReal_le_ofReal (((norm_lieForm_le_iff (norm_nonneg _)).1
        le_rfl ⟨_, hf'⟩).trans hform)
  · have he := realStageStep_apply_eq_averages hS hX hL hm ha haK hV B hj hb hbX
      (fun h ↦ hf (mk_mem_stageVariableBonds.1 h))
    rw [Data.averages_apply_of_le _ _ hj] at he
    rw [bondDeviation_congr he rfl, localReferenceField, bondDeviation_self]
    exact zero_le

/-- **The real-centre estimates for the gauge fixing and the Jacobian** (Core,
`cor:label-data-orders`(iii)). At a regular centre use only the bound of `lem:label-data-real`(ii)
for the next stage and the size of the current coordinates. The threshold `c` is uniform in
the system and the stage. The mean transports of the reference give the internal bond bound
by `lem:axial-smallness`. On two blocks we apply `prop:unit-linearising`(iv) to the reconstructed
field, allowing four coordinate errors per plaquette. -/
theorem exists_isGaugeFixingCentre_isRealNearTrivial (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem}
      {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L} {Kd : BackgroundFieldNumbers} {a : ℝ}
      {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}, 0 ≤ a → a ≤ K.a₁v →
      hX.IsRegularCentre hL 𝔫 Kd a Z → ∀ {m : ℕ} (hm : P.oldOrder n + m < n) {t δ : ℝ},
      0 ≤ t → t ≤ c → ‖Z.coord.toForms m hm‖ ≤ δ → δ ≤ c →
      (∀ p ∈ plaquettesIn (ℓ.oldFarSites P X), (plaqDev (Z.field (m + 1)) p : ℝ) ≤
        t * (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 (m + 1)).plaqMinLayer p)) ^ 2) →
      hX.IsGaugeFixingCentre hL 𝔫 Z hm ∧
      ∀ b ∈ ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm,
        IsRealNearTrivial C.L G (((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex
          (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)) b
            (unitNearRadius 𝔫.cubeTest.r C.L) := by
  by_cases hodd : Odd L
  swap
  · exact ⟨1, one_pos, fun hS ↦ absurd (hS.L_eq ▸ Scales.odd_L _) hodd⟩
  obtain ⟨β, hβ, hg⟩ := exists_isRealNearTrivial_of_bondDeviation_le hr hodd
  obtain ⟨b, hb, hnear⟩ := exists_isNearTrivialWith_fieldAverage hr L
  obtain ⟨u, hu, hax⟩ := exists_norm_sub_one_le_of_transport_eq_one hr hG
  have hL₀ := hodd.pos
  have hr₀ := blockTransportRadius_pos L
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  set Q := 1 + 2 * (L : ℝ) ^ 3 * unitConst r L
  have hQ : 0 < Q := by have := unitConst_pos hr.pos hL₀; positivity
  have ha₇ := unitFixedRadius_pos hr.pos hL₀
  have hc₂ := regAvgSmallConst_pos G hr.pos hL₀
  set d := min (blockTransportRadius L / 16) (β / 8)
  have hd : 0 < d := by positivity
  refine ⟨min (min b (regAvgSmallConst G r L)) (min (β / 4)
    (min (min u (d / (59 * Real.sqrt N)) / (2 * (L : ℝ) ^ 2))
      (min (unitFixedRadius r L / Q) (d / (7 / 6 * Q))))), by positivity, ?_⟩
  intro K eMc C 𝔫 hS h𝔱 n ℓ P X hX hL Kd a Z ha haK hZ m hm t δ ht htc hB hδ hp
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  simp only [le_min_iff] at htc hδ
  obtain ⟨⟨htb, ht₂⟩, htβ, htu, -⟩ := htc
  obtain ⟨-, -, -, hδQ, hδd⟩ := hδ
  rw [le_div_iff₀' hQ] at hδQ
  rw [le_div_iff₀' (by positivity : 0 < 7 / 6 * Q)] at hδd
  rw [le_div_iff₀' (by positivity : 0 < 2 * (C.L : ℝ) ^ 2), le_min_iff,
    le_div_iff₀' (by positivity : 0 < 59 * Real.sqrt N)] at htu
  have hk := hm.trans_le ℓ.ord_le
  have hm' : P.oldOrder n + (m + 1) ≤ n := hm
  let D := hX.stageLocalSeq hL 𝔫 (m + 1)
  let V := hX.realLabelData hL 𝔫 Z.data Z.coord (m + 1)
  let U := (hX.localMinimiser hL 𝔫 (m + 1) V).extend V.background
  let A := hX.localReferenceField hL 𝔫 m hm V
  have H := hS.minimiserHyp_stageLocalSeq hX hL (m + 1)
  have hpart := hX.isPartOfStep_stageLocalSeq hL 𝔫 hm
  have hV := hZ.isRegularData (m + 1) hm'
  have hW := ℓ.oldFarSites_subset P X
  have hU : ∀ p ∈ plaquettesIn (ℓ.oldFarSites P X), (plaqDev U p : ℝ) ≤
      t * (C.spacing 0 / C.spacing (D.plaqMinLayer p)) ^ 2 := by
    intro p h
    have he : plaqDev U p = plaqDev (Z.field (m + 1)) p := by
      change plaqDev ((hX.realLabelConfig hL 𝔫 Z.data Z.coord (m + 1)).extend V.background) p = _
      rw [← hZ.restrict_field _ hm', SupportField.plaqDev_extend_congr V.background
        (Z.field (m + 1)) _ (plaquettesIn_mono hW h), SupportField.extend_restrict]
    rw [he]
    exact hp p h
  have hpair {c} (hc : c ∈ ℓ.stageCoarseBonds P X _ hm) :
      ∀ x μ ν, plaqCorners x μ ν ⊆ C.bondCells hk c →
        (plaqDev U (x, μ, ν) : ℝ) ≤ t * (C.spacing 0 / C.spacing (P.oldOrder n + m)) ^ 2 := by
    have hΩ := D.bondCells_subset_Ω_pred_of_mem_bondsMeeting H.two_mul_L_le hk
      (hpart.coarse_subset_coarse hc)
    exact fun _ _ _ hx ↦ D.plaqDev_le_of_le_plaqMinLayer ht hU
      (hx.trans (hX.bondCells_subset_oldFarSites_of_mem_stageCoarseBonds hL
        (Nat.le_add_right _ _) hc)) (hx.trans hΩ)
  -- The actual fixed bonds and the two-block gauges of the reference field.
  have hset : IsCoordinateSetting G 𝔫.cubeTest.r (ℓ.stageCoordinateSets P X _ hm)
      ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)).toConfig
      (A.cast (ℓ.cellNum_eq_of_lt hm)).toConfig := by
    refine ⟨fun b _ ↦ GField.isGField_toConfig _ b.1 b.2, fun b hb ↦ ?_, fun c hc ↦ ?_⟩
    · have hdata := (localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL ha haK hV).2
      exact congrArg Subtype.val (D.fieldAverage_cast_apply_of_mem_fixedBonds hk H.two_mul_L_le
        hdata (fun c h ↦ H.hasCollar.bondCells_subset H.two_mul_L_le _ (by omega) le_rfl h)
        (hpart.fixedBonds_subset hb))
    · obtain ⟨w, B, hw, -⟩ := hnear rfl hk c U ht htb (hpair hc)
      exact ⟨w, B, hw⟩
  have hdev {b} (hl : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds _ hk.le)
      (hx : b ∈ C.bondsWithin _ hk.le ((C.pi n ℓ.ord_le).unionSites X)) :
      bondDeviation (hX.realLabelData hL 𝔫 Z.data Z.coord m (P.oldOrder n + m)) A b ≤
        ENNReal.ofReal d := by
    rw [hX.realLabelData_of_lt hL 𝔫 hm]
    exact (bondDeviation_realStageStep_le_of_isCoordinateSetting hS hm ha haK hV hset
      ((mul_le_mul_of_nonneg_left hB hQ.le).trans hδQ) hl hx).trans (ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 7 / 6 * Q)).trans hδd))
  constructor
  · -- On a gauge block the transports of the average are one.
    obtain ⟨haxZ, hF⟩ := hZ.isAxialGauge_meanChains hS h𝔱 haK hm'
    refine IsGaugeFixingCentre.of_isAxialGauge haxZ hF fun z hz b hb ↦ ?_
    have haxU : D.IsAxialGauge (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG)
        𝔫.cubeTest.hr U := by
      have h := H.isAxialGaugeOn_axialMinimiser 𝔫.𝔱 (hV.mono (haK.trans hS.a₁v_eq.ge))
      rw [← H.toMinimiserUniquenessHyp.measurableAxialMinimiser_eq] at h
      rw [← h𝔱.transport_eq]
      exact h
    have hD := (mem_inter.1 (mem_stageGaugePoints.1 (Scales.mem_offCentrePoints.1 hz).1)).1
    have hun := (hX.isUnion_stageDomain hm).of_dvd (C.cells_side_dvd_pi hk)
    have hsub : ℓ.stageDomain P X (P.oldOrder n + m) ⊆ D.Ω (P.oldOrder n + m + 1) := by
      unfold D
      rw [stageLocalSeq, DomainSeq.localisedSeq_Ω_of_le hm,
        hX.stageSeq_succ_Ω_eq_union hL m]
      exact subset_inter subset_union_right (hX.stageDomain_subset_minimalDomain hL 𝔫.M₁_le
        𝔫.eMc_add_two_le (Nat.le_add_right _ _) hm)
    have hmem {w} (hw : w ∈ C.blockPts hk (CubeGrid.parent (C.cells _ hk.le) (C.cells _ hk) z)) :
        (C.cells _ hk.le).centre w ∈ ℓ.stageDomain P X (P.oldOrder n + m) :=
      (hun.centre_mem_iff_centre_parent_mem
        (Scales.cells_side_dvd_cells hk.le hk (Nat.le_succ _)) w).2
        ((Scales.mem_blockPts.1 hw).symm ▸ hD)
    have hav := hax .mean hk A (by positivity) htu.1 _ (fun x μ ν hx ↦ ?_)
      (fun w hw ↦ haxU.transport_fieldAverage_eq_one hk (hsub (hmem (Scales.mem_blockPts.2 hw))))
      b.1 b.2 (Scales.mem_blockPts.1 (mem_bondsIn.1 hb).1)
      (Scales.mem_blockPts.1 (mem_bondsIn.1 hb).2)
    · have hdv := (bondDeviation_le_ofReal_iff_norm_sub_le hd.le).1
        (hdev (hX.mem_layerBonds_of_mem_stageBlock hL 𝔫 hz hb).2
          (Scales.mem_bondsWithin.2 ⟨(mem_inter.1 (hmem (mem_bondsIn.1 hb).1)).1,
            (mem_inter.1 (hmem (mem_bondsIn.1 hb).2)).1⟩))
      refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        ((add_le_add hdv (hav.trans htu.2)).trans ?_)
      linarith [show d ≤ blockTransportRadius C.L / 16 from min_le_left _ _]
    · have hfar := hX.stageDomain_subset_oldFarSites (Nat.le_add_right (P.oldOrder n) m)
      refine (plaqDev_fieldAverage_le_two_mul_of_cells C.toScales 𝔫.cubeTest.hr hk hun
        (Nat.le_succ _) ht ht₂ (V := U) (fun _ _ _ hw ↦ D.plaqDev_le_of_le_plaqMinLayer
          ht hU (hw.trans hfar) (hw.trans (hsub.trans (D.Ω_anti (Nat.le_succ _)))))
        _ (fun w hw ↦ ?_)).trans_eq ?_
      · obtain ⟨v, hv, rfl⟩ := DomainSeq.exists_centre_eq_of_mem_plaqCornerSites hw
        exact hmem (hx hv)
      · field_simp
  · -- On a coarse pair, each bond (including a fixed bond) belongs to the layer.
    intro c hc
    have hfar := hX.bondCells_subset_oldFarSites_of_mem_stageCoarseBonds hL
      (Nat.le_add_right _ _) hc
    rw [Data.toComplex, ← GField.toConfig_cast]
    refine hg (C.two_mul_L_add_two_le hk) (A.cast (ℓ.cellNum_eq_of_lt hm))
      ((hX.realLabelData hL 𝔫 Z.data Z.coord m (P.oldOrder n + m)).cast
        (ℓ.cellNum_eq_of_lt hm)) c (by positivity : 0 ≤ 2 * t) hd.le
        (by linarith [show d ≤ β / 8 from min_le_right _ _])
        (C.plaqBoundHS_fieldAverage_blockPair_of_cells 𝔫.cubeTest.hr hk ht ht₂ (hpair hc)) ?_
    intro b hb
    have hl := hX.mem_layerBonds_of_mem_stageBlockPair hL 𝔫 hc hb
    have hx := Scales.unitBond_symm_mem_bondsWithin_of_blockPair (C.isUnion_bondCells hk c)
      (Scales.mem_bondsWithin.2 ⟨C.centre_mem_bondCells_left hk c,
        C.centre_mem_bondCells_right hk c⟩) hb.1 hb.2
    have hh := hdev hl (Scales.bondsWithin_mono (hfar.trans hW) hx)
    simpa only [bondDeviation, GField.cast_apply, Site.cast_eq_natCast_val] using hh

end Label.IsSmallOld

end CoreLean.WilsonLoop
