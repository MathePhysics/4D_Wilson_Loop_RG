module

public import CoreLean.WilsonLoop.Core.ComponentSupport
public import CoreLean.WilsonLoop.Core.LabelDataLastStage

/-!
# The data of a label in a component on the layer zero

Off the support `W⁺` a configuration of a label in a component `X` is continued by the prescribed
data of the layer zero (Core, the convention after `def:successive-sequences`).  These are the data
of the label itself: the steps of the recursion of `def:label-data` change data of the scales `j ≥ h
≥ 1` only, and at the bonds of `X` with no end in `Ω₁` the data of the last stage are those of the
label, since such bonds lie in `W_h`.

## Main statements

* `CoreLean.WilsonLoop.Label.notMem_Ω_one_of_notMem_bondsIn_supportPlus`: a bond which leaves `W⁺`
  has no end in `Ω₁`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.realLabelData_zero`: the recursion keeps the layer zero.
* `CoreLean.WilsonLoop.Label.IsSmallOld.realLabelField_apply_of_notMem`: the field of the label
  at a bond which leaves `W⁺`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.lastStageData_zero_apply`: the data of the last stage on the
  layer zero.
* `CoreLean.WilsonLoop.Label.IsSmallOld.realLabelField_apply_eq_background`: the field of the label
  at a bond of `X` which leaves `W⁺` is the datum of the label.

## References

* Core, the convention after `def:successive-sequences`, `def:label`, `def:label-data`(i), (iii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **A bond which leaves `W⁺` has no end in `Ω₁`** (Core, `def:support`(ii)): the collar of `Ω₁`
lies in `W⁺`. -/
theorem notMem_Ω_one_of_notMem_bondsIn_supportPlus {b : Fin 4 × Site C.size}
    (hb : b ∉ bondsIn ℓ.supportPlus) : b.2 ∉ ℓ.Ω 1 ∧ b.2 + unit _ b.1 ∉ ℓ.Ω 1 := by
  have h2 : 1 ≤ 2 * (C.M * C.L) :=
    Nat.succ_le_of_lt (Nat.mul_pos two_pos (Nat.mul_pos (pow_pos C.L_pos _) C.L_pos))
  have h (x y : Site C.size) (hxy : Blocks.dinf x y ≤ 1) (hy : y ∈ ℓ.Ω 1) : x ∈ ℓ.supportPlus :=
    ℓ.mem_supportPlus_of_dinf_le hy (hxy.trans h2)
  refine ⟨fun h₀ ↦ hb (mem_bondsIn.2 ⟨h _ _ (by simp) h₀, h _ _ (dinf_add_unit ..) h₀⟩),
    fun h₁ ↦ hb (mem_bondsIn.2 ⟨h _ _ ?_ h₁, h _ _ (by simp) h₁⟩)⟩
  rw [Blocks.dinf_comm]
  exact dinf_add_unit ..

namespace IsSmallOld

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **The data of the last stage on the layer zero** (Core, `def:label-data`(i)): at the bonds of
`X` with no end in `Ω₁` they are the data of the label, since these bonds lie in `W_h`. -/
theorem lastStageData_zero_apply {Vn : Config N (C.cellNum n)} {V₀ : ComplexData N C.toScales}
    {B : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} {F : ComplexData N C.toScales}
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X))
    (h₀ : b.2 ∉ ℓ.Ω 1) (h₁ : b.2 + unit _ b.1 ∉ ℓ.Ω 1) :
    hX.lastStageData hL 𝔫 Vn V₀ B F 0 b.1 (b.2.cast C.cellNum_zero.symm) =
      F 0 b.1 (b.2.cast C.cellNum_zero.symm) := by
  have hbX := mem_bondsIn.1 hb
  have e : (C.cells 0 (Nat.zero_le _)).centre (b.2.cast C.cellNum_zero.symm) = b.2 :=
    C.centre_cells_zero_cast b.2
  refine hX.lastStageData_apply_of_mem hL 𝔫 (hi := Nat.zero_le _)
    (b := (b.1, b.2.cast C.cellNum_zero.symm)) (mem_inter.2 ⟨?_, ?_⟩) ?_
  · have hΩ {x : Site C.size} (h : x ∈ (hX.stageLocalSeq hL 𝔫 P.depth).Ω 1) : x ∈ ℓ.Ω 1 :=
      (hX.stageΩ_one P.depth).subset (DomainSeq.localisedSeq_Ω_subset 1 h)
    exact DomainSeq.mem_layerBonds_zero_cast_iff.2 ⟨fun h ↦ h₀ (hΩ h), fun h ↦ h₁ (hΩ h)⟩
  · refine Scales.mem_bondsWithin.2 ⟨e.symm ▸ hbX.1, ?_⟩
    exact Eq.subst (motive := (· ∈ (C.pi n ℓ.ord_le).unionSites X))
      (C.centre_cells_zero_cast_add_unit b.2 b.1).symm hbX.2
  · exact Scales.mem_bondsMeeting.2 (.inl (e.symm ▸
      hX.sdiff_Ω_one_subset_oldNbhd 1 (mem_sdiff.2 ⟨hbX.1, h₀⟩)))

section Recursion

variable [CompactSpace G.carrier]

/-- **The recursion keeps the data of the layer zero** (Core, `def:label-data`(iii)): its steps
change the data of the scales `j ≥ h ≥ 1`. -/
theorem realLabelData_zero (V : Data G C.toScales) (B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG)
    (m : ℕ) : hX.realLabelData hL 𝔫 V B m 0 = V 0 := by
  by_cases hm : P.oldOrder n + m < n
  · have h₁ := hX.isActive.one_le_oldOrder
    rw [hX.realLabelData_of_lt hL 𝔫 hm, realStageStep, stageFieldData_of_ne (by omega)]
    exact realLabelData_zero V B (m + 1)
  · rw [hX.realLabelData_of_not_lt hL 𝔫 hm]
termination_by n - m

/-- **The field of the label at a bond which leaves `W⁺`** (Core, the convention after
`def:successive-sequences`) is the datum of the layer zero of the last stage. -/
theorem realLabelField_apply_of_notMem (V : Data G C.toScales)
    (B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG) (m : ℕ) {b : Fin 4 × Site C.size}
    (hb : b ∉ bondsIn ℓ.supportPlus) :
    hX.realLabelField hL 𝔫 V B m b.1 b.2 = V.background b.1 b.2 := by
  refine (SupportField.extend_of_notMem _ _ fun h ↦
    hb (bondsIn_mono inter_subset_right h)).trans ?_
  rw [Data.background, Data.background, hX.realLabelData_zero hL 𝔫]

variable {hX hL 𝔫}

/-- **The field of the label at a bond of `X` which leaves `W⁺`** (Core, the convention after
`def:successive-sequences`, `def:label-data`(i)) is the datum `F_0` of the label. -/
theorem realLabelField_apply_eq_background {W F : Data G C.toScales} {Vn : Config N (C.cellNum n)}
    {V₀ : ComplexData N C.toScales}
    {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ}
    (hW : W.toComplex = hX.lastStageData hL 𝔫 Vn V₀ B' F.toComplex)
    (B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG) (m : ℕ) {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X)) (hbP : b ∉ bondsIn ℓ.supportPlus) :
    hX.realLabelField hL 𝔫 W B m b.1 b.2 = F.background b.1 b.2 := by
  obtain ⟨h₀, h₁⟩ := notMem_Ω_one_of_notMem_bondsIn_supportPlus hbP
  exact (hX.realLabelField_apply_of_notMem hL 𝔫 W B m hbP).trans <| Subtype.ext <|
    (congrFun₂ (congrFun hW 0) b.1 _).trans (hX.lastStageData_zero_apply hL 𝔫 hb h₀ h₁)

/-- **The configuration of the label continued by the data of the label** (Core, the convention
after `def:successive-sequences`): at the bonds of `X` it is the field of the label. -/
theorem extend_realLabelConfig_eqOnBondsIn {W F : Data G C.toScales} {Vn : Config N (C.cellNum n)}
    {V₀ : ComplexData N C.toScales}
    {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ}
    (hW : W.toComplex = hX.lastStageData hL 𝔫 Vn V₀ B' F.toComplex)
    (B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG) (m : ℕ) :
    EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X)
      ((hX.realLabelConfig hL 𝔫 W B m).extend F.background).toConfig
      (hX.realLabelField hL 𝔫 W B m).toConfig := fun b hb ↦ congrArg Subtype.val <| by
  by_cases h : b ∈ bondsIn (ℓ.componentSupport X)
  · exact SupportField.extend_congr _ _ _ h
  · refine (SupportField.extend_of_notMem _ _ h).trans
      (realLabelField_apply_eq_background hW B m hb fun hbP ↦ h (mem_bondsIn.2
        ⟨mem_componentSupport.2 ⟨(mem_bondsIn.1 hb).1, (mem_bondsIn.1 hbP).1⟩,
          mem_componentSupport.2 ⟨(mem_bondsIn.1 hb).2, (mem_bondsIn.1 hbP).2⟩⟩)).symm

end Recursion

end IsSmallOld

end CoreLean.WilsonLoop.Label
