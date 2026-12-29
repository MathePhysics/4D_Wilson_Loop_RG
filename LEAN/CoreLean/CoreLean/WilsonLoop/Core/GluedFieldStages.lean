module

public import CoreLean.WilsonLoop.Core.GluedFieldAverages
public import CoreLean.WilsonLoop.Core.ThirdLinkAtTerm

/-!
# The data of a label and the averages of the glued field

Core, `eq:third-constraint`, with `lem:third-link-identity` and `def:label-data`.  At a real pair
the data `𝖵^{(0)}_X` of a component are made from those of the last stage through the stages, and
the gauge field of the third pair is the glued field `Label.AreSmallOld.chainGluedField`.  Its
constraint field measures the distance between these data and the averages of the glued field.  This
file bounds the distance on the bonds of the layers of the label in `X^{∼-1} ∩ W⁺`, where the stages
live: from the data to the configuration of the last stage by the coordinates of the stages, and
from there to the glued field by
`Label.AreSmallOld.exists_bondDeviation_averages_chainGluedField_le`.

## Main results

* `Label.AreSmallOld.exists_bondDeviation_realLabelData_averages_chainGluedField_le`: the data of
  the label are within `A(1 + B₆)(B₃a + α₀ + δ + ∑_m δ_m)` of the averages of the glued field, for
  coordinates of the stage `m` which are at most `δ_m`.
* `Label.IsSmallOld.exists_stageData_of_lastStageData`: data of the last stage at a pair, with
  values in `G`, are those of the last stage at a field `V`, which is near the reference data of the
  box on the bonds `𝐁₀`.  With `Label.bondDeviation_chainCutData_le` this gives the hypotheses on
  the boxes in `Label.AreSmallOld.IsGluedNear`.

## Implementation notes

* **Through the stages.**  The Core compares the two on `𝖻(D_j)` by the gauge transformations of
  the frames, `lem:stage-frame`(ii), and so has a bound without `δ_m` for these bonds.  Here the
  distances of the stages are added.  With `δ_m = δ'_{h+m}` the sum has the `N = n - h` terms of
  `labelDataSize`, and tends to `0` with the last coupling, uniformly in the order `n`
  (`AdmissibleConstants.eventually_sum_opThreshold_le`).
* **The order of the constants.**  `A` and `c` depend on `G`, `r_G` and `L` only.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open GaugeGroup SupportField

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The data of the last stage -/

section LastStage

variable {P : OperationParams}

/-- **The bonds of the layers of `𝐁^{(N)}` with an end in `Λ_X` are bonds of the layers of
`𝒮^X_N`** (Core, `def:label-data`(i)), the converse of
`Label.IsSmallOld.mem_layerBonds_stageSeq_of_mem_treatedBox`: they lie in `Ω_n(X)`. -/
theorem IsSmallOld.mem_layerBonds_stageLocalSeq_of_mem_treatedBox
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageSeq hL P.depth).layerBonds i hi)
    (hbΛ : b ∈ C.bondsMeeting i hi (ℓ.treatedBox P X)) :
    b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (by
    rw [stageSeq_Ω, stageΩ_depth hX.isActive.depth_lt.le, reducedΩ_of_gt n.lt_succ_self]) hb
  have hsub : ℓ.oldNbhd X (n - 1) 1 ⊆ minimalΩ C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
      ((C.pi n ℓ.ord_le).unionSites X) n i := by
    rw [minimalΩ_of_le hin]
    refine (hX.oldNbhd_subset_minimalDomain (i := n - 1) (by norm_num) hL 𝔫.M₁_le 𝔫.eMc_add_two_le
      (by omega) (by omega) le_rfl).trans (minimalDomain_anti (by omega))
  obtain ⟨hw₁, hw₂⟩ := Scales.mem_bondsWithin.1 (bondsMeeting_oldNbhd_subset_bondsWithin hi
    (by omega : i ≤ n - 1 + 1) 0 (Scales.bondsMeeting_mono (hX.oldNbhd_subset_oldNbhd
      (j' := n - 1) h1.le (by omega) (by omega) (by norm_num)) hbΛ))
  obtain ⟨h, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
  exact (DomainSeq.mem_layerBonds _).2 ⟨h.imp (fun h ↦ mem_inter.2 ⟨h, hsub hw₁⟩)
    fun h ↦ mem_inter.2 ⟨h, hsub hw₂⟩, fun h ↦ h₁ (mem_inter.1 h).1, fun h ↦ h₂ (mem_inter.1 h).1⟩

/-- The bonds `𝐁₀` of the box are bonds on which the data of the last stage are given. -/
theorem IsSmallOld.boxBonds_subset_stageDataBonds {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (i : ℕ) (hi : i ≤ C.k) :
    hX.boxBonds hL i hi ⊆ hX.stageDataBonds hL 𝔫 P.depth i hi := fun _ hb ↦
  mem_inter.2 ⟨hX.mem_layerBonds_stageLocalSeq_of_mem_treatedBox hL 𝔫 ((hX.mem_boxBonds hL).1 hb).1
    (Scales.bondsMeeting_mono sdiff_subset ((hX.mem_boxBonds hL).1 hb).2.1),
    (hX.le_and_mem_bondsWithin_of_mem hL (R := 1) (.inr hb)).2⟩

namespace IsSmallOld

variable {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G) [CompactSpace G.carrier]

/-- **Data of the last stage with values in `G`** (Core, `def:label-data`(i),
`lem:label-data-real`(i)).  Let the data of the last stage at `Vn`, `V₀`, `B'` and `F` be `W` with
values in `G`, let `Vn` be a gauge field `V'` on the bonds in `X` with no end in `Λ_X`, and let `B'`
on `𝐁₀` have values in `𝔤` with `‖B'‖ ≤ δ`.  Then `W` are the data of `U^{(N)}_{n,X}` for a field
`V`, which is `V'` on the bonds in `X` with no end in `Λ_X` and `F` on the bonds of the scales
`i ≤ h` with an end in `W_h^{∼1}`; the reference data `V₀` have values in `G` on `𝐁₀`, and `V` is
there within `δ` of them. -/
theorem exists_stageData_of_lastStageData (hG : G.LieInput) {Vn : Config N (C.cellNum n)}
    {V₀ : ComplexData N C.toScales} {B : ∀ i, Fin 4 × Site (C.cellNum i) → Mat}
    {F W : Data G C.toScales} {V' : GField G (C.cellNum n)} {δ : ℝ}
    (hW : W.toComplex = hX.lastStageData hL 𝔫 Vn V₀ B F.toComplex)
    (hVn : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X),
      Vn b.1 b.2 = V' b.1 b.2)
    (hB : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B i b ∈ G.lie ∧ ‖B i b‖ ≤ δ) :
    ∃ V W₀ : Data G C.toScales, W = hX.supportStageData hL 𝔫 P.depth V ∧
      (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P X),
        V n b.1 b.2 = V' b.1 b.2) ∧
      (∀ i (hi : i ≤ C.k), i ≤ P.oldOrder n →
        ∀ b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1), V i b.1 b.2 = F i b.1 b.2) ∧
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi,
        (W₀ i b.1 b.2 : GLN) = V₀ i b.1 b.2) ∧
      ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi,
        bondDeviation (V i) (W₀ i) b ≤ ENNReal.ofReal δ := by
  classical
  have hWB (i) (hi : i ≤ C.k) (b) (hb : b ∈ hX.boxBonds hL i hi) :
      (W i b.1 b.2 : GLN) = expU (Complex.I • B i b) * V₀ i b.1 b.2 := by
    refine (congrFun₂ (congrFun hW i) b.1 b.2).trans ?_
    rw [IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hi
      (hX.boxBonds_subset_stageDataBonds hL 𝔫 i hi hb), ComplexData.piecewise_apply_of_mem hi hb]
  -- the reference data have values in `G` on `𝐁₀`
  let W₀ : Data G C.toScales := fun i μ y ↦
    if h : V₀ i μ y ∈ G.carrier then ⟨V₀ i μ y, h⟩ else 1
  have hW₀ (i) (hi : i ≤ C.k) (b) (hb : b ∈ hX.boxBonds hL i hi) :
      (W₀ i b.1 b.2 : GLN) = V₀ i b.1 b.2 := by
    refine congrArg Subtype.val (dite_eq_left (?_ : V₀ i b.1 b.2 ∈ G.carrier))
    rw [← inv_mul_eq_iff_eq_mul.2 (hWB i hi b hb)]
    exact G.carrier.mul_mem (G.carrier.inv_mem (expU_I_smul_mem (hB i hi b hb).1))
      (W i b.1 b.2).2
  let V : Data G C.toScales := Data.piecewise
    (fun i hi ↦ if i ≤ P.oldOrder n then C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) else ∅)
      F (Data.piecewise (hX.boxBonds hL) W (Data.ofLayer n V'))
  have hVF (i) (hi : i ≤ C.k) (hih : i ≤ P.oldOrder n) (b)
      (hb : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
      V i b.1 b.2 = F i b.1 b.2 := Data.piecewise_apply_of_mem hi (by simpa [hih] using hb)
  have hVB (i) (hi : i ≤ C.k) (b) (hb : b ∈ hX.boxBonds hL i hi) : V i b.1 b.2 = W i b.1 b.2 := by
    refine (Data.piecewise_apply_of_notMem hi ?_).trans (Data.piecewise_apply_of_mem hi hb)
    split_ifs
    exacts [((hX.mem_boxBonds hL).1 hb).2.2, notMem_empty _]
  have hVn' (b) (hb : b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P X)) : V n b.1 b.2 = V' b.1 b.2 := by
    have hlt := hX.oldOrder_lt
    refine (Data.piecewise_apply_of_notMem ℓ.ord_le (by simp [not_le.2 hlt])).trans
      ((Data.piecewise_apply_of_notMem ℓ.ord_le fun h ↦ ?_).trans (by simp [Data.ofLayer]))
    exact (mem_sdiff.1 hb).2 (Scales.bondsMeeting_mono sdiff_subset ((hX.mem_boxBonds hL).1 h).2.1)
  refine ⟨V, W₀, ?_, hVn', hVF, hW₀, fun i hi b hb ↦ ?_⟩
  · exact Data.toComplex_injective (hW.trans (hX.lastStageData_eq_toComplex hL 𝔫
      (fun b hb ↦ (hVn b hb).trans (congrArg Subtype.val (hVn' b hb)).symm)
      (fun i hi b hb ↦ (hWB i hi b hb).symm.trans (congrArg Subtype.val (hVB i hi b hb)).symm)
      fun i hi hih b _ hb ↦ (hVF i hi hih b hb).symm))
  · obtain ⟨hB₁, hB₂⟩ := hB i hi b hb
    refine (bondDeviation_le_of_apply_eq_expChart_mul (g := 1) (X := LieSpace.mk (hG := hG)
      (B i b) hB₁) ((hVB i hi b hb).trans (Subtype.ext ?_))).trans (ENNReal.ofReal_le_ofReal ?_)
    · rw [Subgroup.coe_mul, LieSpace.coe_expChart, one_smul, LieSpace.val_mk, hW₀ i hi b hb]
      exact hWB i hi b hb
    · rwa [abs_one, one_mul, LieSpace.val_mk]

end IsSmallOld

end LastStage

/-! ### The data of the label -/

namespace AreSmallOld

variable [CompactSpace G.carrier]

/-- **The data of the label are near the averages of the glued field** (Core, `eq:third-constraint`,
with `lem:third-link-identity`).  There are `c > 0` and `A ≥ 1`, depending on `G`, `r_G` and `L`
only, with the following property.  Let `K` and `Kd` be numbers of `thm:minimiser` and of
`lem:support-moved-minimiser` with `B₃a^v_1 ≤ c`.  Let `W` be the data of the last stage at a field
`V` on the support `X ∩ W⁺` of the stages, let the data of the stages for `W` and coordinates `B`
with `‖B_m‖ ≤ δ_m` be regular on `X ∩ W⁺` with `a ≤ a^v_1`, and let the two sides of the glued field
be near the last stage (`IsGluedNear`, with `a` and `δ`).  Let the glued field be regular with
`α₀ ≤ c`, and let the numbers of the stages be small against `a^v_1`.  Then on the bonds of the
layers of the label with both ends in `X^{∼-1} ∩ W⁺` the data of the label are within
`A(1 + B₆)(B₃a + α₀ + δ + ∑_{m < N} δ_m)` of the averages of the glued field. -/
theorem exists_bondDeviation_realLabelData_averages_chainGluedField_le [NeZero N] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
      {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → HasSupportMovedMinimiser K hr hG Kd → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.B₃ * K.a₁v ≤ c → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {k : ℕ}, k ≤ 3 →
      ∀ {V W F V₂ : Data G C.toScales} {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG}
      {F₂ : GField G C.size} {a α₀ δ : ℝ} {δB : ℕ → ℝ}, 0 ≤ a → a ≤ K.a₁v → 0 ≤ α₀ →
      α₀ ≤ c → 0 ≤ δ → Kd.Cd' * (A * ((1 + Kd.B₆) * (K.B₃ * a + δ))) ≤ K.a₁v →
      (∀ m, m < P.depth → Kd.Cd' * (A * (K.B₃ * a + (1 + Kd.B₆) * δB m)) ≤ K.a₁v) →
      W.EqOnLayers ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
        ((h𝒳 X hX).stageLocalData hL 𝔫 P.depth V) →
      (∀ m, m < P.depth → IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 m)
        (ℓ.componentSupport X) ((h𝒳 X hX).realLabelData hL 𝔫 W B m) a) →
      (∀ m hm, ‖B.toForms m hm‖ ≤ δB m) →
      h𝒳.IsGluedNear hX hL 𝔫 k V F V₂ F₂ a δ →
      restrict (ℓ.bodyDomain X k) (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) ∈
        regularFields ((h𝒳.chainOldSeq hL).localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁
          (ℓ.bodyDomain X k) 𝔫.cubeTest.heMc 𝔫.toBoundaryParams.eMc_le_eM le_rfl n ℓ.ord_le)
            (ℓ.bodyDomain X k) 𝔫.cubeTest.hG α₀ →
      ∀ {i : ℕ} (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → b ∈ C.bondsWithin i hi ℓ.supportPlus →
        bondDeviation ((h𝒳 X hX).realLabelData hL 𝔫 W B 0 i) (Data.averages 𝔫.cubeTest.hr
          (h𝒳.chainGluedField 𝔫.toBoundaryParams hL F F₂) i) b ≤
            ENNReal.ofReal (A * ((1 + Kd.B₆) *
              (K.B₃ * a + α₀ + δ + ∑ m ∈ range P.depth, δB m))) := by
  obtain ⟨c₁, A₁, hc₁, hA₁, H₁⟩ :=
    IsSmallOld.exists_bondDeviation_averages_realLabelConfig_le hr hG L
  obtain ⟨c₂, A₂, hc₂, hA₂, H₂⟩ := exists_bondDeviation_averages_chainGluedField_le hr hG L
  refine ⟨min c₁ c₂, A₁ + A₂, by positivity, by linarith, ?_⟩
  intro K Kd eMc C 𝔫 hS h𝔱 hKd hMc hBa n ℓ P 𝒳 h𝒳 X hX hL k hk V W F V₂ B F₂ a α₀ δ δB ha haK hα₀
    hαc hδ hε hεB hW hreg hB hN hG' i hi b hb hbI hbP
  simp only [le_min_iff] at hBa hαc
  have hB₆ := Kd.B₆_nonneg
  have hα : 0 ≤ K.B₃ * a := mul_nonneg K.B₃_nonneg ha
  have hCd' : 0 ≤ Kd.Cd' := by nlinarith [Kd.one_le_Cd, Kd.one_add_four_mul_Cd_le]
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel (h𝒳 X hX).isActive.depth_lt.le
  have h0 : 0 < P.depth := by have := (h𝒳 X hX).oldOrder_lt; omega
  have hδB (m) (hm : m < P.depth) : 0 ≤ δB m := (norm_nonneg _).trans (hB m (by omega))
  have hsum : 0 ≤ ∑ m ∈ range P.depth, δB m := sum_nonneg fun m hm ↦ hδB m (mem_range.1 hm)
  -- the last stage
  have hWN : (h𝒳 X hX).realLabelData hL 𝔫 W B P.depth = W :=
    (h𝒳 X hX).realLabelData_of_not_lt hL 𝔫 (by omega)
  have HS := hS.minimiserHyp_stageLocalSeq (h𝒳 X hX) hL P.depth
  have HU := HS.toMinimiserUniquenessHyp
  have hregV : IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) W a :=
    (hW.isRegularData_iff HU.two_mul_L_le HS.hasCollar).2 hN.inner.isRegularData_stage
  have hUN : (h𝒳 X hX).realLabelConfig hL 𝔫 W B P.depth =
      (h𝒳 X hX).stageMinimiser hL 𝔫 P.depth V := by
    rw [IsSmallOld.realLabelConfig, hWN, IsSmallOld.stageMinimiser_eq_localMinimiser,
      IsSmallOld.localMinimiser, IsSmallOld.localMinimiser, HU.measurableAxialMinimiser_eq]
    exact hW.axialMinimiser_eq HU.two_mul_L_le HS.hasCollar _ _ _ _
  -- the data of the label are the averages of the first configuration
  have hbX := Scales.bondsWithin_mono (componentInterior_subset X) hbI
  have hb₀ := (h𝒳 X hX).mem_layerBonds_stageLocalSeq_zero hL 𝔫 hb hbI
  have hV := IsSmallOld.realLabelData_zero_eq_averages hS (h𝒳 X hX) hL ha haK (hreg 0 h0) hi hb hbI
    hbP
  rw [bondDeviation_congr hV rfl]
  have h₁ := H₁ hS h𝔱 hKd hMc hBa.1 (h𝒳 X hX) hL (W := W) (B := B) (δ := δB) ha
    (Nat.zero_le P.depth) hdepth.le (fun m _ hm ↦ ?_) (fun m hm _ _ ↦ hB m hm) (fun m _ hm ↦ ?_)
    (restrict_extend ((h𝒳 X hX).realLabelData hL 𝔫 W B 0).background _)
    (restrict_extend 1 ((h𝒳 X hX).realLabelConfig hL 𝔫 W B P.depth)) (hi := hi)
    (subset_inter (bondCells_subset_unionSites_of_mem_layerBonds hb hbX)
      (ℓ.containsLayerBlocks_supportPlus i hi b hb (Scales.mem_bondsWithin.1 hbP).1
        (Scales.mem_bondsWithin.1 hbP).2))
    (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb₀).1)
  · have h₂ := H₂ hS h𝔱 hKd hMc hBa.2 hk ha hα₀ hαc.2 hδ ?_ hN hG'
      ((restrict_extend 1 ((h𝒳 X hX).realLabelConfig hL 𝔫 W B P.depth)).trans hUN) hi b hb hbI
        hbP
    · refine (bondDeviation_le_add _ _ _ b).trans ((add_le_add h₁ h₂).trans ?_)
      rw [← ENNReal.ofReal_add (by rw [← range_eq_Ico]; positivity) (by positivity), ← range_eq_Ico]
      refine ENNReal.ofReal_le_ofReal ?_
      have e₁ : 0 ≤ A₁ * ((1 + Kd.B₆) * (K.B₃ * a + α₀ + δ)) := by positivity
      have e₂ : 0 ≤ A₂ * ((1 + Kd.B₆) * ∑ m ∈ range P.depth, δB m) := by positivity
      linear_combination e₁ + e₂
    · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ ?_) hCd').trans hε
      · linarith
      · positivity
  · rcases Nat.lt_or_ge (m + 1) P.depth with h | h
    · exact hreg _ h
    · obtain h : m + 1 = P.depth := by omega
      rw [h, hWN]
      exact hregV
  · have := hδB m hm
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ ?_) hCd').trans (hεB m hm)
    · linarith
    · positivity

end AreSmallOld

end CoreLean.WilsonLoop.Label
