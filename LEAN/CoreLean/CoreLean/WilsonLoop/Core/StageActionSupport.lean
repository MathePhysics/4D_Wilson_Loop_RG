module

public import CoreLean.WilsonLoop.Core.ActionOffSupport
public import CoreLean.WilsonLoop.Core.ComplexMinimiserOffSupport
public import CoreLean.WilsonLoop.Core.LabelDataCentre
public import CoreLean.WilsonLoop.Core.OldRegionDistance
public import CoreLean.WilsonLoop.Core.PlaquetteActionOn

/-!
# The configurations of a stage at the bonds of the layer zero

The configurations `c^{(m)}_X` of the label are formed on the support `X ∩ W⁺` and continued by the
prescribed data of the layer zero (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:label`).
The actions of the label run over the plaquettes of `X`.  At complex data of a stage which agree on
the layer zero the configurations agree at the bonds with no end in `Ω₁`, so that in a difference of
actions only the plaquettes in the support remain.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.mem_plaquettesIn_componentSupport`: the plaquettes of `X`
  away from the old region lie in the support.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.pairMinimiser_apply_eq`: the configurations at two
  data which agree on the layer zero.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.plaquetteActionOn_pairMinimiser_sub_eq`: the
  difference of the actions.

## References

* Core, `def:label`, `def:label-data`, the convention after `def:successive-sequences`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedVariational SequenceIndex _root_.CoreLean.GaugeGroup

/-- **A plaquette of `X` which is not in `W_h^{∼(k+1)}` lies in the support `X ∩ W⁺`** (Core, the
convention after `def:successive-sequences`): a corner off `W⁺` lies in `W_h`, and the others are
within one lattice step of it. -/
theorem Label.IsSmallOld.mem_plaquettesIn_componentSupport {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) {k : ℕ}
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X))
    (hk : p ∉ plaquettesIn (ℓ.oldNbhd X (P.oldOrder n) (k + 1))) :
    p ∈ plaquettesIn (ℓ.componentSupport X) := by
  obtain ⟨hlt, hpX⟩ := mem_plaquettesIn.1 hp
  refine mem_plaquettesIn.2 ⟨hlt, fun z hz ↦ hX.mem_componentSupport_of_notMem_oldNbhd (k := k)
    (hpX hz) fun hzk ↦ hk (mem_plaquettesIn.2 ⟨hlt, fun y hy ↦ ?_⟩)⟩
  exact Label.mem_oldNbhd_succ_of_dinf_le_two_mul hX.oldOrder_lt hzk
    ((dinf_le_one_of_mem_plaqCorners hlt.ne hz hy).trans (Nat.mul_pos two_pos (pow_pos C.L_pos _)))

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ}

/-- **The rows of a move** (Core, `eq:moved-data`): data which are `e^{iY}` times those of `G` on
the bonds of the layers, with `Y` in `𝔤^c` and `‖Y‖ ≤ s ≤ 1/9`, are the data moved by rows of the
polydisc of the radius `s`. -/
theorem DomainSeq.exists_rows_of_isMoveOn {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    {D : DomainSeq S e he R} {V : Data G S} {W : ComplexData N S} {s : ℝ} (hs : 0 ≤ s)
    (hs9 : s ≤ 1 / 9)
    (hW : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi) (V.toComplex i) s (W i)) :
    ∃ b ∈ rowPolydiscC G (LBond D.toSeqDom) s,
      retainedBackgroundMovedData (V.toLayer D) b = W.toLayer D := by
  have h := ComplexData.layerRows_toLayer_mem_rowPolydiscC (D := D) (V := W) (V' := V.toComplex) hs
    (by linarith [Real.log_two_gt_d9]) hW
  rw [ComplexData.toLayer_toComplex] at h
  refine ⟨_, h, funext fun c ↦ expU_I_smul_layerRows_mul ?_⟩
  have hc := (hW c.scale c.2.1).norm_mul_inv_sub_one_le (by linarith) (D.mem_layerBonds_lbondSite c)
  exact hc.trans_lt (by linarith)

/-- **The configurations of a stage at the bonds of the layer zero** (Core, `def:label`): let `W₁`,
`W₂` be complex data which on the layers of the stage `m` are those of the centre moved by rows of
at most `s`.  At a bond with no end in `Ω₁` at which `W₁` and `W₂` agree, the configurations of the
stage at `W₁` and `W₂` agree: in the support they are the datum, and off it the continuation. -/
theorem HasSupportMovedMinimiser.pairMinimiser_apply_eq (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {C : CubeSystem} {𝔫 : StageNumbers C G}
    (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L} {a : ℝ} (ha : 0 ≤ a)
    (haK : Kd.Cd' * a ≤ K.a₁v) {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}
    (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z) {m : ℕ} (hm : P.oldOrder n + m ≤ n)
    {W₁ W₂ : ComplexData N C.toScales} {s : ℝ} (hsa : s ≤ Kd.Cd * a) (hs : s < Real.log 2)
    (hW₁ : ∃ b ∈ rowPolydiscC G (LBond (hX.stageLocalSeq hL 𝔫 m).toSeqDom) s,
      retainedBackgroundMovedData ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toLayer
        (hX.stageLocalSeq hL 𝔫 m)) b = W₁.toLayer (hX.stageLocalSeq hL 𝔫 m))
    (hW₂ : ∃ b ∈ rowPolydiscC G (LBond (hX.stageLocalSeq hL 𝔫 m).toSeqDom) s,
      retainedBackgroundMovedData ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toLayer
        (hX.stageLocalSeq hL 𝔫 m)) b = W₂.toLayer (hX.stageLocalSeq hL 𝔫 m))
    {b : Fin 4 × Site C.size} (hb : b.2 ∉ (hX.stageLocalSeq hL 𝔫 m).Ω 1)
    (hb' : b.2 + unit _ b.1 ∉ (hX.stageLocalSeq hL 𝔫 m).Ω 1)
    (h₀ : (b.1, b.2.cast C.cellNum_zero.symm) ∈
        (hX.stageLocalSeq hL 𝔫 m).layerBonds 0 (Nat.zero_le _) →
      W₂ 0 b.1 (b.2.cast C.cellNum_zero.symm) = W₁ 0 b.1 (b.2.cast C.cellNum_zero.symm)) :
    hX.pairMinimiser hL 𝔫 Z m W₂ b.1 b.2 = hX.pairMinimiser hL 𝔫 Z m W₁ b.1 b.2 := by
  obtain ⟨μ, x⟩ := b
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL m
  have hbase := (hS.isBackgroundCentre hMc h𝔫 ha haK hZ).isBase m hm
  have hsρ : s ≤ Z.radius := hZ.radius_eq ▸ hsa
  by_cases hbW : (μ, x) ∈ bondsIn (ℓ.componentSupport X)
  swap
  · have hoff {W : ComplexData N C.toScales}
        (hW : ∃ b ∈ rowPolydiscC G (LBond (hX.stageLocalSeq hL 𝔫 m).toSeqDom) s,
          retainedBackgroundMovedData ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toLayer
            (hX.stageLocalSeq hL 𝔫 m)) b = W.toLayer (hX.stageLocalSeq hL 𝔫 m)) :
        hX.pairMinimiser hL 𝔫 Z m W μ x = (Z.field m).toConfig μ x := by
      obtain ⟨B, hB, hBW⟩ := hW
      refine hbase.complexAxialMinimiser_apply_of_notMem_bondsIn H.hasCollar ?_ hbW
      have hrows : layerRows (retainedBackgroundMovedData ((hX.realLabelData hL 𝔫 Z.data Z.coord
          m).toLayer (hX.stageLocalSeq hL 𝔫 m)) B) ((hX.realLabelData hL 𝔫 Z.data Z.coord
            m).toLayer (hX.stageLocalSeq hL 𝔫 m)) = B := funext fun c ↦
        layerRows_eq_of_eq_expU_mul (((norm_le_pi_norm B c).trans hB.2).trans_lt hs) rfl
      rw [← hBW, hrows]
      exact ⟨hB.1, hB.2.trans hsρ⟩
    exact (hoff hW₂).trans (hoff hW₁).symm
  have hl : (μ, x.cast C.cellNum_zero.symm) ∈
      (hX.stageLocalSeq hL 𝔫 m).layerBonds 0 (Nat.zero_le _) := by
    rw [DomainSeq.mem_layerBonds]
    refine ⟨Or.inl ((hX.stageLocalSeq hL 𝔫 m).Ω_zero ▸ mem_univ _), fun h' ↦ hb ?_, fun h' ↦ hb' ?_⟩
    · exact Eq.subst (motive := (· ∈ (hX.stageLocalSeq hL 𝔫 m).Ω 1)) (C.centre_cells_zero_cast x) h'
    · exact Eq.subst (motive := (· ∈ (hX.stageLocalSeq hL 𝔫 m).Ω 1))
        (C.centre_cells_zero_cast_add_unit x μ) h'
  have hin {W : ComplexData N C.toScales}
      (hW : ∃ b ∈ rowPolydiscC G (LBond (hX.stageLocalSeq hL 𝔫 m).toSeqDom) s,
        retainedBackgroundMovedData ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toLayer
          (hX.stageLocalSeq hL 𝔫 m)) b = W.toLayer (hX.stageLocalSeq hL 𝔫 m)) :
      hX.pairMinimiser hL 𝔫 Z m W μ x = W 0 μ (x.cast C.cellNum_zero.symm) := by
    obtain ⟨B, hB, hBW⟩ := hW
    have h := hbase.complexAxialMinimiser_apply_eq_datum 𝔫.cubeTest.hr H.two_mul_L_le H.a₀v_nonneg
      H.a₀v_le H.hasCollar hsρ hs hB hbW hb hb' hl
    rw [hBW] at h
    exact h.trans (ComplexData.toLayer_toLBond W (Nat.zero_le _) _ hl)
  rw [hin hW₁, hin hW₂]
  exact h₀ hl

/-- **The difference of the actions of a stage at two complex data which agree on the layer zero**
(Core, the convention after `def:successive-sequences`): the plaquettes of a region `Y` which are
not in `W⁺` cancel. -/
theorem HasSupportMovedMinimiser.plaquetteActionOn_pairMinimiser_sub_eq
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {C : CubeSystem}
    {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
    {hL : 28 ≤ C.L} {a : ℝ} (ha : 0 ≤ a) (haK : Kd.Cd' * a ≤ K.a₁v)
    {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z) {m : ℕ}
    (hm : P.oldOrder n + m ≤ n) {W₁ W₂ : ComplexData N C.toScales} {s : ℝ}
    (hsa : s ≤ Kd.Cd * a) (hs : s < Real.log 2)
    (hW₁ : ∃ b ∈ rowPolydiscC G (LBond (hX.stageLocalSeq hL 𝔫 m).toSeqDom) s,
      retainedBackgroundMovedData ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toLayer
        (hX.stageLocalSeq hL 𝔫 m)) b = W₁.toLayer (hX.stageLocalSeq hL 𝔫 m))
    (hW₂ : ∃ b ∈ rowPolydiscC G (LBond (hX.stageLocalSeq hL 𝔫 m).toSeqDom) s,
      retainedBackgroundMovedData ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toLayer
        (hX.stageLocalSeq hL 𝔫 m)) b = W₂.toLayer (hX.stageLocalSeq hL 𝔫 m))
    {Y : Finset (Site C.size)}
    (h₀ : ∀ b ∈ bondsIn Y, b.2 ∉ (hX.stageSeq hL m).Ω 1 →
      (b.1, b.2.cast C.cellNum_zero.symm) ∈
        (hX.stageLocalSeq hL 𝔫 m).layerBonds 0 (Nat.zero_le _) →
      W₂ 0 b.1 (b.2.cast C.cellNum_zero.symm) = W₁ 0 b.1 (b.2.cast C.cellNum_zero.symm))
    (ζ : Site C.size × Fin 4 × Fin 4 → ℝ) :
    plaquetteActionOn Y ζ (hX.pairMinimiser hL 𝔫 Z m W₂) -
        plaquetteActionOn Y ζ (hX.pairMinimiser hL 𝔫 Z m W₁) =
      plaquetteActionOn (Y ∩ ℓ.supportPlus) ζ (hX.pairMinimiser hL 𝔫 Z m W₂) -
        plaquetteActionOn (Y ∩ ℓ.supportPlus) ζ (hX.pairMinimiser hL 𝔫 Z m W₁) :=
  (hX.hasCollar_stageSeq_supportPlus hL m).plaquetteActionOn_sub_eq ζ fun b hbY hb hb' ↦
    hS.pairMinimiser_apply_eq hMc h𝔫 ha haK hZ hm hsa hs hW₁ hW₂
      (fun h ↦ hb (DomainSeq.localisedSeq_Ω_subset 1 h))
      (fun h ↦ hb' (DomainSeq.localisedSeq_Ω_subset 1 h)) (h₀ b hbY hb)

/-- **The steps of the recursion do not change the data of the layer zero** (Core,
`def:label-data`(iii)): they change the data of the scales `j ≥ h ≥ 1`. -/
theorem Label.IsSmallOld.pairLabelData_zero {C : CubeSystem}
    {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (W : ComplexData N C.toScales)
    (A : Label.StageForms N C n P) {m : ℕ} (hm : P.oldOrder n + m ≤ n) :
    hX.pairLabelData hL 𝔫 Z W A m 0 = W 0 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
  induction d generalizing m with
  | zero => rw [hX.pairLabelData_of_not_lt hL 𝔫 Z (by omega)]
  | succ d ih =>
    have h₁ := hX.isActive.one_le_oldOrder
    rw [hX.pairLabelData_of_lt hL 𝔫 Z (by omega), complexStageData,
      Function.update_of_ne (by omega : 0 ≠ P.oldOrder n + m)]
    exact ih (by omega) (by omega)

/-- **The action of a stage at two sets of coordinates** (Core, the convention after
`def:successive-sequences`): where the data of the stage are moves of those of the centre by at most
`s ≤ 1/9`, the plaquettes of a region `Y` which are not in `W⁺` cancel in the difference of the
actions, as the coordinates do not enter the data of the layer zero. -/
theorem HasSupportMovedMinimiser.plaquetteActionOn_pairLabelConfig_sub_eq
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {C : CubeSystem}
    {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
    {hL : 28 ≤ C.L} {a : ℝ} (ha : 0 ≤ a) (haK : Kd.Cd' * a ≤ K.a₁v)
    {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z) {m : ℕ}
    (hm : P.oldOrder n + m ≤ n) {W : ComplexData N C.toScales} {A₁ A₂ : Label.StageForms N C n P}
    {s : ℝ} (hs₀ : 0 ≤ s) (hsa : s ≤ Kd.Cd * a) (hs : s ≤ 1 / 9)
    (hA₁ : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
      ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) s (hX.pairLabelData hL 𝔫 Z W A₁ m i))
    (hA₂ : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
      ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) s (hX.pairLabelData hL 𝔫 Z W A₂ m i))
    (Y : Finset (Site C.size)) (ζ : Site C.size × Fin 4 × Fin 4 → ℝ) :
    plaquetteActionOn Y ζ (hX.pairLabelConfig hL 𝔫 Z W A₂ m) -
        plaquetteActionOn Y ζ (hX.pairLabelConfig hL 𝔫 Z W A₁ m) =
      plaquetteActionOn (Y ∩ ℓ.supportPlus) ζ (hX.pairLabelConfig hL 𝔫 Z W A₂ m) -
        plaquetteActionOn (Y ∩ ℓ.supportPlus) ζ (hX.pairLabelConfig hL 𝔫 Z W A₁ m) :=
  hS.plaquetteActionOn_pairMinimiser_sub_eq hMc h𝔫 ha haK hZ hm hsa
    (by linarith [Real.log_two_gt_d9]) (DomainSeq.exists_rows_of_isMoveOn hs₀ hs hA₁)
    (DomainSeq.exists_rows_of_isMoveOn hs₀ hs hA₂) (fun b _ _ _ ↦ by
      rw [hX.pairLabelData_zero hL Z W A₂ hm, hX.pairLabelData_zero hL Z W A₁ hm]) ζ

end CoreLean.WilsonLoop

end

end
