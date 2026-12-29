module

public import CoreLean.WilsonLoop.Core.ComplexComparisonAction
public import CoreLean.WilsonLoop.Core.OldRegionRowGrowth
public import CoreLean.WilsonLoop.Core.StageActionSupport

/-!
# The data of the first stage at complex data — `prop:wilson-local-complex`, Steps 1 and A

The configuration `c^{(0)}_X` of a small and old component at complex data `W` is the move of its
value `c_r` at real data `V'`.  This file has the relation of the two data, in which the rows of `W`
against `V'` vanish at the bonds with an end in `W_h^{∼1}` and are small near the old region.  In
the difference of the actions of the two configurations on `W_h^{∼3}` the plaquettes which are not
in `W⁺` cancel, as the data of the layer zero agree there.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.IsFirstStageMove`: the relation of the data.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.plaquetteActionOn_oldNbhd_sub_eq`: the plaquettes
  off `W⁺` cancel.

## References

* Core, `prop:wilson-local-complex` (Steps 1 and A), `def:label`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks RetainedVariational SequenceIndex _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The configuration of a stage at real data is the axial minimiser for the mean transports. -/
theorem HistoryTests.MinimiserSetting.localMinimiser_eq_axialMinimiser {eMc : ℕ} {C : CubeSystem}
    {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (m : ℕ) (V : Data G C.toScales) :
    hX.localMinimiser hL 𝔫 m V = axialMinimiser 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m)
      (ℓ.componentSupport X) 𝔫.cubeTest.hG
      (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v
      𝔫.cubeTest.a₁v V := by
  rw [Label.IsSmallOld.localMinimiser,
    (h𝔫.minimiserHyp_stageLocalSeq hX hL m).toMinimiserUniquenessHyp.measurableAxialMinimiser_eq,
    h𝔱.transport_eq]

/-- **The data of the first stage are a complex move of real data near the old region** (Core,
`prop:wilson-local-complex`, Step 1, for `V' = 𝖵^{(0)}_X[V]` and `W = 𝖵^{(0)}_X[e^{i𝔠}V]`), with the
numbers `β` and `β₂`: `V'` are data of `G`, regular with the constant `a` and within `t` of those of
the centre `Z`, `2t + 9(β a_n + β₂) ≤ a`, and `W` is `e^{iY}` times `V'` on the bonds of the layers
of `𝒮^X_0`, with `Y` in `𝔤^c` and

* `‖Y‖ ≤ β a_n + β₂` at every bond;
* `‖Y‖ ≤ β a_i + β₂` at a bond of the layer `i < n₀` with an end in `Λ_X`;
* `Y = 0` at a bond with an end in `W_h^{∼1}`. -/
structure Label.IsSmallOld.IsFirstStageMove {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (a t : ℝ)
    (V' : Data G C.toScales) (W : ComplexData N C.toScales) (β β₂ : ℝ) : Prop where
  nonneg_left : 0 ≤ β
  nonneg_right : 0 ≤ β₂
  /-- The real data are regular. -/
  isRegularData : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 0)
    (ℓ.componentSupport X) V' a
  nonneg_deviation : 0 ≤ t
  /-- The real data are near those of the centre. -/
  deviation_le : ∀ c, ‖((V'.toLayer (hX.stageLocalSeq hL 𝔫 0) c *
    ((hX.realLabelData hL 𝔫 Z.data Z.coord 0).toLayer (hX.stageLocalSeq hL 𝔫 0) c)⁻¹ : GLN) :
      Mat) - 1‖ ≤ t
  small : 2 * t + 9 * (β * C.spacing n + β₂) ≤ a
  /-- The bound at every bond. -/
  isMoveOn : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 0).layerBonds i hi)
    (V'.toComplex i) (β * C.spacing n + β₂) (W i)
  /-- The bound in the box. -/
  isMoveOn_treatedBox : ∀ i (hi : i ≤ C.k), i < P.baseOrder C n →
    G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 0).layerBonds i hi ∩
      C.bondsMeeting i hi (ℓ.treatedBox P X)) (V'.toComplex i) (β * C.spacing i + β₂) (W i)
  /-- Both data are the field of the label near `W_h`. -/
  eq_of_mem_oldNbhd : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 0).layerBonds i hi,
    b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → W i b.1 b.2 = V'.toComplex i b.1 b.2

omit [NeZero N] in
/-- **The rows of complex data of the first stage against real ones** (Core,
`prop:wilson-local-complex`, Step 1): the rows of the layers have the bounds of `IsFirstStageMove`,
and `W` is `V'` moved by them. -/
theorem Label.IsSmallOld.IsFirstStageMove.exists_rows {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
    {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {a t : ℝ}
    {V' : Data G C.toScales} {W : ComplexData N C.toScales} {β β₂ : ℝ}
    (h : hX.IsFirstStageMove hL 𝔫 Z a t V' W β β₂) (hs : β * C.spacing n + β₂ ≤ 1 / 9) :
    ∃ b ∈ rowPolydiscC G (LBond (hX.stageLocalSeq hL 𝔫 0).toSeqDom) (β * C.spacing n + β₂),
      retainedBackgroundMovedData (V'.toLayer (hX.stageLocalSeq hL 𝔫 0)) b =
        W.toLayer (hX.stageLocalSeq hL 𝔫 0) ∧
      (∀ c, (c.1.2.2, (hX.stageLocalSeq hL 𝔫 0).lbondSite c) ∈
        C.bondsMeeting c.scale c.2.1 (ℓ.oldNbhd X (P.oldOrder n) 1) → b c = 0) ∧
      (∀ c, c.scale < P.baseOrder C n → (c.1.2.2, (hX.stageLocalSeq hL 𝔫 0).lbondSite c) ∈
        C.bondsMeeting c.scale c.2.1 (ℓ.treatedBox P X) →
          ‖b c‖ ≤ β * C.spacing c.scale + β₂) := by
  have hsn := C.spacing_pos n
  have hβ := h.nonneg_left
  have hβ₂ := h.nonneg_right
  have hW := h.isMoveOn
  obtain ⟨s, hs'⟩ : ∃ s, s = β * C.spacing n + β₂ := ⟨_, rfl⟩
  rw [← hs'] at hs hW ⊢
  have hs₀ : 0 ≤ s := by rw [hs']; positivity
  have hs₂ : s < Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨layerRows (W.toLayer (hX.stageLocalSeq hL 𝔫 0))
    (V'.toComplex.toLayer (hX.stageLocalSeq hL 𝔫 0)),
    ComplexData.layerRows_toLayer_mem_rowPolydiscC hs₀ hs₂ hW, funext fun c ↦ ?_, fun c hc ↦ ?_,
    fun c hc hcΛ ↦ ?_⟩
  · exact expU_I_smul_layerRows_mul (((hW _ c.2.1).norm_mul_inv_sub_one_le (by linarith)
      ((hX.stageLocalSeq hL 𝔫 0).mem_layerBonds_lbondSite c)).trans_lt (by linarith))
  · refine layerRows_eq_of_eq_expU_mul (by rw [norm_zero]; exact Real.log_pos one_lt_two) ?_
    exact (h.eq_of_mem_oldNbhd _ c.2.1 _
      ((hX.stageLocalSeq hL 𝔫 0).mem_layerBonds_lbondSite c) hc).trans
      ((one_mul _).symm.trans (by rw [smul_zero, expU_zero]; rfl))
  · obtain ⟨B, -, hBn, hBe⟩ := h.isMoveOn_treatedBox _ c.2.1 hc _
      (mem_inter.2 ⟨(hX.stageLocalSeq hL 𝔫 0).mem_layerBonds_lbondSite c, hcΛ⟩)
    have hlt : β * C.spacing c.scale + β₂ ≤ s := by
      rw [hs']
      have := C.spacing_monotone (hc.le.trans (by
        have := hX.isActive.baseOrder_add_one_lt; omega : P.baseOrder C n ≤ n))
      gcongr
    exact (congrArg norm (layerRows_eq_of_eq_expU_mul
      ((hBn.trans hlt).trans_lt hs₂) hBe)).trans_le hBn

/-- **The plaquettes of the old region off `W⁺`** (Core, `prop:wilson-local-complex`, Step A: "on
plaquettes of `X` not contained in `W⁺` the old action is constant in the parameters"): the
configurations at `W` and at the real data `V'` have the same difference of the actions on
`W_h^{∼3}` and on its part in `W⁺`.  Off `Ω₁` the sites of `X` lie in `W_h`, where the two data
agree. -/
theorem HasSupportMovedMinimiser.plaquetteActionOn_oldNbhd_sub_eq
    (hS : HasSupportMovedMinimiser K hr hG Kd) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {C : CubeSystem} {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) {n : ℕ}
    {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
    {hL : 28 ≤ C.L} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {a t : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1 / 32)
    (har : a ≤ r) (haK : Kd.Cd' * a ≤ K.a₁v) (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z)
    {V' : Data G C.toScales} {W : ComplexData N C.toScales} {β β₂ : ℝ}
    (h : hX.IsFirstStageMove hL 𝔫 Z a t V' W β β₂) (ζ : Site C.size × Fin 4 × Fin 4 → ℝ) :
    plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) ζ (hX.pairMinimiser hL 𝔫 Z 0 W) -
        plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3) ζ
          (hX.pairMinimiser hL 𝔫 Z 0 V'.toComplex) =
      plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3 ∩ ℓ.supportPlus) ζ
          (hX.pairMinimiser hL 𝔫 Z 0 W) -
        plaquetteActionOn (ℓ.oldNbhd X (P.oldOrder n) 3 ∩ ℓ.supportPlus) ζ
          (hX.pairMinimiser hL 𝔫 Z 0 V'.toComplex) := by
  have ht := h.nonneg_deviation
  have hsm := h.small
  obtain ⟨s, hs⟩ : ∃ s, s = β * C.spacing n + β₂ := ⟨_, rfl⟩
  have hs₀ : 0 ≤ s := by
    have := h.nonneg_left; have := h.nonneg_right; have := C.spacing_pos n
    rw [hs]; positivity
  obtain ⟨b, hb, hdata, -⟩ := h.exists_rows (by linarith)
  rw [← hs] at hsm hb
  set D := hX.stageLocalSeq hL 𝔫 0 with hD
  set V₀ := hX.realLabelData hL 𝔫 Z.data Z.coord 0 with hV₀
  have hdev := h.deviation_le
  -- the rows of the two data against the centre
  have hA : D.dataRows V' V₀ ∈ rowPolydiscC G (LBond D.toSeqDom) (2 * t) :=
    rowPolydisc_subset_rowPolydiscC (DomainSeq.dataRows_mem_rowPolydisc hr (by linarith)
      (fun c ↦ (hdev c).trans (by linarith)) fun c ↦
        (DomainSeq.norm_dataRows_le ((hdev c).trans (by linarith))).trans (by linarith [hdev c]))
  have hV'A : retainedBackgroundMovedData (V₀.toLayer D) (D.dataRows V' V₀) = V'.toLayer D :=
    funext fun c ↦
      DomainSeq.retainedBackgroundMovedData_dataRows ((hdev c).trans_lt (by linarith))
  have hW : ∃ b' ∈ rowPolydiscC G (LBond D.toSeqDom) a,
      retainedBackgroundMovedData (V₀.toLayer D) b' = W.toLayer D := by
    refine ⟨_, chartTranslation_mem_rowPolydiscC hG hA hb (by linarith) (by linarith)
      (by linarith), funext fun c ↦ ?_⟩
    rw [← hdata, ← hV'A]
    exact (congrArg (· * V₀.toLayer D c) (expU_chartTranslation (hA.2.trans (by linarith))
      (hb.2.trans (by linarith)) c)).trans (mul_assoc _ _ _)
  have hV : ∃ b' ∈ rowPolydiscC G (LBond D.toSeqDom) a,
      retainedBackgroundMovedData (V₀.toLayer D) b' = V'.toComplex.toLayer D :=
    ⟨_, rowPolydiscC_mono (by linarith) hA, hV'A⟩
  refine hS.plaquetteActionOn_pairMinimiser_sub_eq hMc h𝔫 ha haK hZ (P.oldOrder_le n)
    (le_mul_of_one_le_left ha Kd.one_le_Cd) (by linarith [Real.log_two_gt_d9]) hV hW
    (fun b hb hbΩ hl ↦ h.eq_of_mem_oldNbhd 0 _ _ hl (Scales.mem_bondsMeeting.2 (.inl ?_))) ζ
  rw [Label.IsSmallOld.stageSeq_Ω, Label.stageΩ_zero] at hbΩ
  exact (congrArg (· ∈ ℓ.oldNbhd X (P.oldOrder n) 1) (C.centre_cells_zero_cast b.2)).mpr
    (hX.sdiff_Ω_one_subset_oldNbhd 1 (mem_sdiff.2
      ⟨hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num) (mem_bondsIn.1 hb).1, hbΩ⟩))

end CoreLean.WilsonLoop
