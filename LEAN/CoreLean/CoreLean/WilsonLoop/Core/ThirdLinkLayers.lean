module

public import CoreLean.WilsonLoop.Core.ChainHypotheses
public import CoreLean.WilsonLoop.Core.LastStageNear

/-!
# The averages of the last stage of a component and those of the cut sequence

The chain compares the background `U^{(0)}_n` of a term with the member `U_{1,2}` of the cut
sequence (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:third-link-identity`): the averages
of the two are within `α₁` on the bonds of the layers of the label.  In a treated component `X` the
stages lead from the field of the label to the averages of the configuration `U^{(N)}_{n,X}` of the
last stage (`Core/LabelStageAverages.lean`).  This file bounds the remaining step, from the averages
of `U^{(N)}_{n,X}` to those of `U_{1,2}`.

In `X` the cut sequence is the last sequence of the stages except next to the surface `∂𝒲₂`, and the
data of the two are near each other.  So the data of `U_{1,2}` satisfy the hypotheses of
`Core/LastStageNear.lean`, which bounds the averages on every bond with an end in the domain of its
scale of the cut sequence localised to `X`.  The other bonds of the layers of the label lie in
`𝒲₃ \ 𝒲₁`, where both averages are near `1`.

## Main definitions

* `CoreLean.WilsonLoop.Label.AreSmallOld.LastStageCutHyp`: the hypotheses on the data of the two
  configurations.

## Main statements

In `CoreLean.WilsonLoop.Label.AreSmallOld`:

* `LastStageCutHyp.isLastStageNear`: the data of `U_{1,2}` are near those of the last stage.
* `exists_deviationOnLayersLe_chainCutField`: the averages on the layers of the localised cut
  sequence.
* `exists_bondDeviation_averages_chainCutField_le`: the averages on the layers of the label.

## References

* Core, `lem:third-link-identity`, `prop:chain-regular`, `eq:cut-trivial`, `def:chain-sequences`,
  `lem:chain-sequences`, `def:chain-members`(i), `def:successive-sequences`, `prop:comparison`(i),
  `lem:support-moved-minimiser`, `cor:axial-straight`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open SupportField

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

variable (h𝒳 : ℓ.AreSmallOld P 𝒳) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

/-! ### The averages of the two configurations -/

section Averages

variable [CompactSpace G.carrier]

/-- **The data of the last stage of a component and of the cut sequence** (Core,
`prop:chain-regular`, `lem:third-link-identity`), for the data `V = V''` of a term, the data
`W = V^{(N)}` of the last stage, and the data `W₀` of the box: the data of `U^{(N)}_{n,X}` and of
`U_{1,2}` are regular with a constant `a`, the data `W` are `V''` on the bonds with an end in `X`,
and on the bonds `𝐁₀` of the box `V''` is within `δ` of `𝖵^c`. -/
structure LastStageCutHyp (V W W₀ : Data G C.toScales) (a δ : ℝ) : Prop where
  /-- The data of `U^{(N)}_{n,X}` are regular on `X ∩ W⁺`. -/
  isRegularData_stage : IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth)
    (ℓ.componentSupport X) ((h𝒳 X hX).stageLocalData hL 𝔫 P.depth W) a
  /-- The data `𝖵^c` of `U_{1,2}` are regular on `W⁺`. -/
  isRegularData_cut : IsRegularData 𝔫.cubeTest.hr cutSeq[h𝒳, hL, 𝔫.toBoundaryParams]
    ℓ.supportPlus (ℓ.chainCutData P 𝒳 V W₀) a
  /-- The data `V^{(N)}` are `V''` in the component. -/
  data_eq : ∀ i (hi : i ≤ C.k), ∀ b ∈ C.bondsMeeting i hi ((C.pi n ℓ.ord_le).unionSites X),
    W i b.1 b.2 = V i b.1 b.2
  /-- `V''` is within `δ` of `𝖵^c` on `𝐁₀`. -/
  bondDeviation_le : ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
    bondDeviation (V i) (ℓ.chainCutData P 𝒳 V W₀ i) b ≤ ENNReal.ofReal δ

/-- **The data of `U_{1,2}` are near those of the last stage** (Core, `def:chain-members`(i),
`prop:chain-regular`): data with `LastStageCutHyp` satisfy the hypotheses `IsLastStageNear` for the
cut sequence on `W⁺`. -/
theorem LastStageCutHyp.isLastStageNear {V W W₀ : Data G C.toScales} {a δ : ℝ}
    (h : LastStageCutHyp h𝒳 hX hL 𝔫 V W W₀ a δ) :
    h𝒳.IsLastStageNear hX hL 𝔫 cutSeq[h𝒳, hL, 𝔫.toBoundaryParams] ℓ.supportPlus W
      (ℓ.chainCutData P 𝒳 V W₀) a δ := by
  have hdata {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
      (hb : b ∈ C.bondsMeeting i hi ((C.pi n ℓ.ord_le).unionSites X)) :
      ℓ.chainCutData P 𝒳 V W₀ i b.1 b.2 = ℓ.chainCutData P 𝒳 W W₀ i b.1 b.2 := by
    by_cases h₁ : b ∈ ℓ.chainBoxBonds P 𝒳 i hi
    · rw [chainCutData, chainCutData, Data.piecewise_apply_of_mem hi h₁,
        Data.piecewise_apply_of_mem hi h₁]
    by_cases h₂ : b ∈ ℓ.chainCutTrivialBonds P 𝒳 i hi
    · rw [chainCutData_of_mem_chainCutTrivialBonds hi h₂,
        chainCutData_of_mem_chainCutTrivialBonds hi h₂]
    · rw [chainCutData_of_notMem_of_notMem hi h₁ h₂, chainCutData_of_notMem_of_notMem hi h₁ h₂,
        h.data_eq i hi b hb]
  refine h𝒳.isLastStageNear_of_eq_chainCutData hX hL 𝔫 (W₀ := W₀) (fun _ ↦ subset_rfl)
    (fun _ _ _ _ hx ↦ hx) ?_ h.isRegularData_stage h.isRegularData_cut (fun i hi b hb ↦ ?_)
    fun i hi b _ hb ↦ hdata hi (Scales.bondsWithin_subset_bondsMeeting _
      (Scales.bondsWithin_mono inter_subset_left hb))
  · have hX' := h𝒳 X hX
    have hn₁ : 1 ≤ n := by have := hX'.oldOrder_lt; omega
    rw [inter_eq_right.2 fun x hx ↦ ?_]
    · exact ((CubeGrid.isUnion_unionSites X).sdiff hX'.isUnion_treatedBox).of_dvd
        (C.cells_side_dvd_pi ℓ.ord_le)
    obtain ⟨hxX, hxΛ⟩ := mem_sdiff.1 hx
    have h₁ := (h𝒳.chainOldSeq hL).Ω_anti hn₁ (h𝒳.treatedRegion_sdiff_subset_chainOldΩ
      (mem_sdiff.2 ⟨unionSites_subset_treatedRegion hX hxX, fun h ↦ hxΛ
        (h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2 ⟨h, hxX⟩)⟩))
    rw [chainOldSeq_Ω, h𝒳.chainOldΩ_one] at h₁
    exact ℓ.support_subset_supportPlus (ℓ.Ω_one_subset_support hn₁ h₁)
  · -- the bonds `𝐁₀` meet the component
    have hbX : b ∈ C.bondsMeeting i hi ((C.pi n ℓ.ord_le).unionSites X) :=
      Scales.bondsMeeting_mono (fun x hx ↦ (h𝒳 X hX).treatedBox_subset_unionSites
        (mem_sdiff.1 hx).1) (((h𝒳 X hX).mem_boxBonds hL).1 hb).2.1
    rw [bondDeviation_congr (h.data_eq i hi b hbX) (hdata hi hbX).symm]
    exact h.bondDeviation_le i hi b hb

variable [NeZero N]

omit h𝒳 hX hL 𝔫 in
/-- **The averages of the configuration of the last stage next to `∂𝒲₂`** (Core, the proof of
`prop:chain-regular`, `lem:third-link-identity`).  There are `C_s ≥ 1` and `c_s > 0`, depending on
`G`, `r_G` and `L` only, such that for data with `LastStageCutHyp`, `B₃a ≤ c_s`, the averages of
`U^{(N)}_{n,X}` are within `C_s B₃a + δ` of `1` on the bonds of `T^{(i)}`, `i ≤ h`, in
`X ∩ (𝒲₃ \ 𝒲₁)`: this set lies in the layer `h`, where the data are within `δ` of `𝖵^c = 1`. -/
theorem exists_bondDeviation_averages_stageMinimiser_one_le {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ}
      {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
      {V W W₀ : Data G C.toScales} {a δ : ℝ}, 0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ cs → 0 ≤ δ →
      LastStageCutHyp h𝒳 hX hL 𝔫 V W W₀ a δ → ∀ {U : GField G C.size},
      restrict (ℓ.componentSupport X) U = (h𝒳 X hX).stageMinimiser hL 𝔫 P.depth W →
      ∀ {i : ℕ} {hi : i ≤ C.k}, i ≤ P.oldOrder n →
      ∀ b ∈ C.bondsWithin i hi (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X),
        bondDeviation (Data.averages 𝔫.cubeTest.hr U i) 1 b ≤
          ENNReal.ofReal (Cs * (K.B₃ * a) + δ) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ :=
    exists_bondDeviation_averages_stageMinimiser_one_le_of_data hr hG L
  exact ⟨Cs, hCs, cs, hcs, fun hS h𝔱 _ _ _ _ _ _ _ _ _ _ _ _ _ ha haK hac hδ hD ↦
    H hS h𝔱 ha haK hac hδ hD.isRegularData_stage hD.isLastStageNear.bondDeviation_one_le⟩

omit hX in
/-- **The hypotheses of `thm:minimiser` hold for the cut sequence on `W⁺`** in the setting of
`thm:minimiser` for the tests (Core, `def:chain-members`(i) and the remark after it;
`BoundaryParams.IsOfMinimiser.minimiserHyp_chainCutSeq` for the boundary numbers). -/
theorem minimiserHyp_chainCutSeq_of_minimiserSetting {𝔫 : StageNumbers C G} {r : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {eMc : ℕ}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) :
    cutSeq[h𝒳, hL, 𝔫.toBoundaryParams].MinimiserHyp 𝔫.cubeTest.hr ℓ.supportPlus 𝔫.cubeTest.hG
      𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v K.B₃ := by
  obtain ⟨W, hW⟩ := hS.exists_support_toDomainSeq_eq_supportPlus ℓ
  rw [← hW]
  exact hS.minimiserHyp hS.eMc_eq.ge _ (h𝒳.chainCutSupport hL 𝔫.M₁_le 𝔫.eMc_add_two_le W)

omit hX 𝔫 in
/-- **`U_{1,2}` on `W⁺` is the minimiser in the axial gauge for the mean transports** (Core,
`def:chain-members`(i)), in the setting of `thm:minimiser` for the tests. -/
theorem restrict_chainCutField_eq {𝔫 : StageNumbers C G} {r : ℝ} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {eMc : ℕ}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports) {V W₀ : Data G C.toScales} :
    restrict ℓ.supportPlus (h𝒳.chainCutField 𝔫.toBoundaryParams hL V W₀) =
      axialMinimiser 𝔫.cubeTest.hr cutSeq[h𝒳, hL, 𝔫.toBoundaryParams] ℓ.supportPlus 𝔫.cubeTest.hG
        (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
          (ℓ.chainCutData P 𝒳 V W₀) := by
  rw [restrict_chainCutField, ← h𝔱.transport_eq]
  exact congrFun ((h𝒳.minimiserHyp_chainCutSeq_of_minimiserSetting hL
    hS).toMinimiserUniquenessHyp.measurableAxialMinimiser_eq 𝔫.𝔱) _

omit h𝒳 hX hL 𝔫 in
/-- **The averages of the configurations of the last stage and of the cut sequence on the layers**
(Core, `prop:chain-regular`, `lem:third-link-identity`, `prop:comparison`(i)).  There are `C_s ≥ 1`
and `c_s > 0`, depending on `G`, `r_G` and `L` only, such that for data with `LastStageCutHyp`,
`B₃a ≤ c_s`, the averages of `U^{(N)}_{n,X}` and of `U_{1,2}` are within `C_s B₃a + δ` of each other
on the bonds of the layers of the cut sequence localised to `X` with both ends in `X ∩ W⁺`.

Next to `∂𝒲₂` the bond lies in `𝒲₃ \ 𝒲₁`, where the data of `U_{1,2}` are `1`
(`exists_bondDeviation_averages_stageMinimiser_one_le`).  Elsewhere the two sequences have the same
domains.  On a bond of a layer of `{Ω''_i}` both averages are data, `V''` and `𝖵^c`.  The other
bonds are the outer ones of the localisation; they lie in `X \ Λ_X ⊆ Ω''_n`, where the average of
`U^{(N)}_{n,X}` is that of `Q^{s*}_n V''`, and the one of `U_{1,2}` is near it. -/
theorem exists_deviationOnLayersLe_chainCutField {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ}
      {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
      {V W W₀ : Data G C.toScales} {a δ : ℝ}, 0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ cs → 0 ≤ δ →
      LastStageCutHyp h𝒳 hX hL 𝔫 V W W₀ a δ → ∀ {U : GField G C.size},
      restrict (ℓ.componentSupport X) U = (h𝒳 X hX).stageMinimiser hL 𝔫 P.depth W →
      (Data.averages 𝔫.cubeTest.hr U).DeviationOnLayersLe
        (h𝒳.cutSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X ∩ ℓ.supportPlus)
        (Data.averages 𝔫.cubeTest.hr (h𝒳.chainCutField 𝔫.toBoundaryParams hL V W₀))
        (Cs * (K.B₃ * a) + δ) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_deviationOnLayersLe_of_isLastStageNear hr hG L
  refine ⟨Cs, hCs, cs, hcs, ?_⟩
  intro K eMc C 𝔫 hS h𝔱 n ℓ P 𝒳 h𝒳 X hX hL V W W₀ a δ ha haK hac hδ hD U hU
  exact H hS h𝔱 ha haK hac hδ
    (h𝒳.minimiserHyp_chainCutSeq_of_minimiserSetting hL hS).toMinimiserUniquenessHyp
    hD.isLastStageNear hU (h𝒳.restrict_chainCutField_eq hL hS h𝔱)

omit hX 𝔫 in
/-- **The averages of `U_{1,2}` next to `∂𝒲₂`** (Core, `eq:cut-trivial`, `lem:third-link-identity`).
There are `A ≥ 1` and `c > 0`, depending on `G` and `r_G` only, such that, if `U_{1,2}` lies in the
set `𝔘(α₀)` of the old sequence, `0 ≤ α₀ ≤ c`, and its data `𝖵^c` are regular, its averages are
within `A α₀` of `1` on the bonds of `T^{(i)}`, `i ≤ h`, in `𝒲₃ \ 𝒲₁` with no end in `Ω''_{i+1}`:
there the cut sequence can be finer than the old one, and its data are `1`
(`exists_norm_averages_sub_one_le_of_layerBonds`). -/
theorem exists_bondDeviation_averages_chainCutField_one_le {r : ℝ} (hr : G.IsLogRadius r) :
    ∃ A c : ℝ, 1 ≤ A ∧ 0 < c ∧ ∀ {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
      {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L}
      {V W₀ : Data G C.toScales} {α₀ : ℝ}, 0 ≤ α₀ → α₀ ≤ c → 𝒳.Nonempty →
      IsRegularData 𝔫.cubeTest.hr cutSeq[h𝒳, hL, 𝔫.toBoundaryParams] ℓ.supportPlus
        (ℓ.chainCutData P 𝒳 V W₀) K.a₁v →
      h𝒳.chainCutMember 𝔫.toBoundaryParams hL V W₀ ∈
        regularFields (h𝒳.chainOldSeq hL) ℓ.supportPlus 𝔫.cubeTest.hG α₀ →
      ∀ {i : ℕ} {hi : i ≤ C.k}, i ≤ P.oldOrder n → ∀ b ∈ C.bondsWithin i hi (ℓ.chainCollar P 𝒳),
        b ∉ C.bondsMeeting i hi (ℓ.chainOldΩ P 𝒳 (i + 1)) →
        bondDeviation (Data.averages 𝔫.cubeTest.hr
          (h𝒳.chainCutField 𝔫.toBoundaryParams hL V W₀) i) 1 b ≤ ENNReal.ofReal (A * α₀) := by
  obtain ⟨A, c, hA, hc, H⟩ := exists_norm_averages_sub_one_le_of_layerBonds hr
  refine ⟨A, c, hA, hc, ?_⟩
  intro hG L K eMc C 𝔫 hS n ℓ P 𝒳 h𝒳 hL V W₀ α₀ hα₀ hαc h𝒳₀ hV hmem i hi hih b hb hbΩ
  obtain ⟨X, hX⟩ := h𝒳₀
  have hh₁ := (h𝒳 X hX).isActive.one_le_oldOrder
  have hh : P.oldOrder n ≤ C.k := (P.oldOrder_le n).trans ℓ.ord_le
  have HC := (h𝒳.minimiserHyp_chainCutSeq_of_minimiserSetting hL hS).toMinimiserUniquenessHyp
  have hsub : ℓ.chainCollar P 𝒳 ⊆ ℓ.supportPlus ∩ (h𝒳.chainOldSeq hL).Ω (P.oldOrder n) :=
    fun x hx ↦ by
      have hxΩ := h𝒳.chainCollar_subset_chainOldΩ hx
      refine mem_inter.2 ⟨?_, hxΩ⟩
      have h1 := (h𝒳.chainOldSeq hL).Ω_anti hh₁ hxΩ
      rw [chainOldSeq_Ω, h𝒳.chainOldΩ_one] at h1
      exact ℓ.support_subset_supportPlus (ℓ.Ω_one_subset_support (hh₁.trans (P.oldOrder_le n)) h1)
  have hB : 0 ≤ A * α₀ := mul_nonneg (by linarith) hα₀
  obtain rfl := hS.r_eq
  refine (bondDeviation_le_ofReal_iff hB).2 ?_
  have key := H cutSeq[h𝒳, hL, 𝔫.toBoundaryParams] hh
    (h𝒳.isUnion_chainCollar (e := P.oldOrder n) (by omega) _)
    (U := h𝒳.chainCutField 𝔫.toBoundaryParams hL V W₀) hα₀ hαc
    (fun x ν ρ hx ↦ plaqDev_extend_le_of_mem_regularFields _ 𝔫.cubeTest.hG hα₀ hmem _ hh
      (hx.trans hsub))
    (fun j hj _ c hc hcY ↦ (averages_chainCutField_of_isRegularData HC
      (hV.mono hS.a₁v_eq.ge) hj hc
        (Scales.bondsWithin_mono (hsub.trans inter_subset_left) hcY)).trans
        (h𝒳.chainCutData_eq_one hL hj ((DomainSeq.mem_layerBonds _).1 hc).1 hcY))
    i hi hih b hb fun h ↦ hbΩ (Scales.bondsMeeting_mono (chainCutΩ_subset_chainOldΩ _) h)
  have hL₁ : (((C.L : ℝ) ^ 2)⁻¹) ^ (P.oldOrder n - i) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ h1))
  simpa using key.trans (mul_le_of_le_one_right hB hL₁)

omit h𝒳 hX hL 𝔫 in
/-- **The averages of `U^{(N)}_{n,X}` and of `U_{1,2}` on the layers of the label** (Core,
`lem:third-link-identity`, `prop:chain-regular`, `prop:comparison`(i),
`lem:support-moved-minimiser`).  There are `c > 0` and `A ≥ 1`, depending on `G`, `r_G` and `L`
only, with the following property.  Let `K` and `Kd` be numbers of `thm:minimiser` and
`lem:support-moved-minimiser` with `B₃a^v_1 ≤ c`, let the data have `LastStageCutHyp` with the
constants `a` and `δ`, let `U_{1,2}` lie in the set `𝔘(α₀)` of the old sequence on `W⁺`, `α₀ ≤ c`,
and let `C'_d A (1 + B₆)(B₃a + δ) ≤ a^v_1`.  Then the averages of every continuation of
`U^{(N)}_{n,X}` and those of `U_{1,2}` are within `A (1 + B₆)(B₃a + α₀ + δ)` of each other on the
bonds of the layers of the label with both ends in `X^{∼-1} ∩ W⁺`.

A bond with an end in the domain of its scale of the cut sequence localised to `X` has the bound of
`DomainSeq.exists_bondDeviation_averages_minimisers_le`, from the one on the layers of this
sequence.  The others lie next to `∂𝒲₂`, where both averages are near `1`. -/
theorem exists_bondDeviation_averages_chainCutField_le {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
      {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports → HasSupportMovedMinimiser K hr hG Kd → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.B₃ * K.a₁v ≤ c → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
      {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
      {V W W₀ : Data G C.toScales} {a α₀ δ : ℝ}, 0 ≤ a → 0 ≤ α₀ → α₀ ≤ c → 0 ≤ δ →
      Kd.Cd' * (A * ((1 + Kd.B₆) * (K.B₃ * a + δ))) ≤ K.a₁v →
      LastStageCutHyp h𝒳 hX hL 𝔫 V W W₀ a δ →
      h𝒳.chainCutMember 𝔫.toBoundaryParams hL V W₀ ∈
        regularFields (h𝒳.chainOldSeq hL) ℓ.supportPlus 𝔫.cubeTest.hG α₀ →
      ∀ {U : GField G C.size},
      restrict (ℓ.componentSupport X) U = (h𝒳 X hX).stageMinimiser hL 𝔫 P.depth W →
      ∀ {i : ℕ} (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.componentInterior X) → b ∈ C.bondsWithin i hi ℓ.supportPlus →
        bondDeviation (Data.averages 𝔫.cubeTest.hr U i) (Data.averages 𝔫.cubeTest.hr
          (h𝒳.chainCutField 𝔫.toBoundaryParams hL V W₀) i) b ≤
            ENNReal.ofReal (A * ((1 + Kd.B₆) * (K.B₃ * a + α₀ + δ))) := by
  obtain ⟨C₁, hC₁, c₁, hc₁, H₁⟩ := exists_bondDeviation_averages_stageMinimiser_one_le hr hG L
  obtain ⟨A₃, c₃, hA₃, hc₃, H₃⟩ := exists_bondDeviation_averages_chainCutField_one_le hr
  obtain ⟨c₂, A₂, hc₂, hA₂, H₂⟩ := exists_bondDeviation_averages_le_of_isLastStageNear hr hG L
  refine ⟨min (min c₁ c₂) c₃, C₁ + A₃ + A₂, by positivity, by linarith, ?_⟩
  intro K Kd eMc C 𝔫 hS h𝔱 hKd hMc hBa n ℓ P 𝒳 h𝒳 X hX hL V W W₀ a α₀ δ ha hα₀ hαc hδ hε hD hmem U
    hU i hi b hb hbI hbW
  simp only [le_min_iff] at hBa hαc
  obtain ⟨⟨hBc₁, hBc₂⟩, -⟩ := hBa
  have hB₆ := Kd.B₆_nonneg
  have hα : 0 ≤ K.B₃ * a := mul_nonneg K.B₃_nonneg ha
  have hCd' : 0 ≤ Kd.Cd' := by nlinarith [Kd.one_le_Cd, Kd.one_add_four_mul_Cd_le]
  -- the numbers
  obtain ⟨T, hT⟩ : ∃ T, T = (1 + Kd.B₆) * (K.B₃ * a + δ) := ⟨_, rfl⟩
  have hBαδ : K.B₃ * a + δ ≤ T := hT ▸ le_mul_of_one_le_left (by positivity) (by linarith)
  have hT₀ : 0 ≤ T := by linarith
  have hT' : T ≤ (1 + Kd.B₆) * (K.B₃ * a + α₀ + δ) :=
    hT ▸ mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hα₀' : α₀ ≤ (1 + Kd.B₆) * (K.B₃ * a + α₀ + δ) :=
    (by linarith : α₀ ≤ K.B₃ * a + α₀ + δ).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  rw [← hT] at hε
  have haK : a ≤ K.a₁v := by
    have h₁ := Kd.le_of_Cd'_mul_le (by positivity) hε
    have h₂ : T ≤ (C₁ + A₃ + A₂) * T := le_mul_of_one_le_left hT₀ (by linarith)
    have h₃ := le_mul_of_one_le_left ha K.one_le_B₃
    linarith
  have hBaK : K.B₃ * a ≤ K.B₃ * K.a₁v := mul_le_mul_of_nonneg_left haK K.B₃_nonneg
  have hN := hD.isLastStageNear
  obtain hbc | ⟨hih, hbY, hbn⟩ :=
    h𝒳.mem_bondsMeeting_cutSeqOn_or_mem_chainCollar hL 𝔫 hb hbI
  · obtain ⟨W', hW'⟩ := hS.exists_support_toDomainSeq_eq_supportPlus ℓ
    have hW₂ : (h𝒳.chainCutSupport hL 𝔫.M₁_le 𝔫.eMc_add_two_le W').sites = ℓ.supportPlus := hW'
    obtain ⟨hw₁, hw₂⟩ := Scales.mem_bondsWithin.1 hbW
    refine (H₂ hS h𝔱 hKd hMc hBc₂ (h𝒳.chainCutSupport hL 𝔫.M₁_le 𝔫.eMc_add_two_le W') ha hδ ?_
      (hW₂ ▸ hN) hU (hW₂ ▸ h𝒳.restrict_chainCutField_eq hL hS h𝔱 (V := V) (W₀ := W₀))
      (hW₂ ▸ subset_inter (subset_inter (bondCells_subset_unionSites_of_mem_layerBonds hb
        (Scales.bondsWithin_mono (componentInterior_subset X) hbI))
          (ℓ.containsLayerBlocks_supportPlus i hi b hb hw₁ hw₂))
          (ℓ.containsLayerBlocks_supportPlus i hi b hb hw₁ hw₂)) hbc).trans
        (ENNReal.ofReal_le_ofReal ?_)
    · rw [← hT]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hT₀) hCd').trans hε
    · rw [← hT]
      exact mul_le_mul (by linarith) hT' hT₀ (by linarith)
  · -- the bond lies next to the surface
    have h₁ := H₁ hS h𝔱 ha haK (hBaK.trans hBc₁) hδ hD hU (hi := hi) hih b hbY
    have h₃ := H₃ hS hα₀ hαc.2 ⟨X, hX⟩ (hD.isRegularData_cut.mono haK) hmem (hi := hi) hih b
      (Scales.bondsWithin_mono inter_subset_left hbY) hbn
    rw [bondDeviation_comm] at h₃
    refine (bondDeviation_le_add _ 1 _ b).trans ((add_le_add h₁ h₃).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hT₁ : C₁ * (K.B₃ * a) + δ ≤ C₁ * T := by nlinarith
    have h₄ := mul_le_mul_of_nonneg_left hT' (by linarith : 0 ≤ C₁)
    have h₅ := mul_le_mul_of_nonneg_left hα₀' (by linarith : 0 ≤ A₃)
    have h₆ : 0 ≤ A₂ * ((1 + Kd.B₆) * (K.B₃ * a + α₀ + δ)) := by positivity
    linarith

end Averages

end CoreLean.WilsonLoop.Label.AreSmallOld
