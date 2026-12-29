module

public import CoreLean.WilsonLoop.Core.OperationHistory
public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.ChainBoxRegularData
public import CoreLean.WilsonLoop.Core.ChainOldData
public import CoreLean.WilsonLoop.Core.HistoryLayerPlaquettes
public import CoreLean.WilsonLoop.Core.HistoryRegularOperation
public import CoreLean.WilsonLoop.Core.LabelBackgroundLocality

/-!
# The new background as the background of the new label — `prop:history-regular`(ii)

An operation of the order `n` on a label `ℓ` with the data `V` gives, at a new field `V_n`, the
label `ℓ'` with the data `V'`: they are `V_n` near `𝒵` and `V` elsewhere.  The Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) has two descriptions of the new background `U_n`.  In
`def:density`(i) it is the minimiser of `ℓ'` for `V'`; in `def:chain-members`(iii) it is the end of
the chain, the minimiser on `W⁺ ∪ 𝒵` for the new data formed from `V''`.  This file proves that they
are equal, and that the data `V'` have a history if `V` has one and the tests of the operation pass.
So `prop:history-regular`(ii) bounds the plaquettes of the end of the chain.  It is the bound (E1)
of the gauge field at the new background, which `lem:component-hypotheses`(ii) uses.

## Main statements

* `Label.LayerPlaquettesLE.congr`, `Label.LayerPlaquettesLE.gauge`: the bound of the plaquettes in
  the layers reads the field on `W⁺` only, and is gauge invariant.
* `Label.RChoice.TreatsSmallOld.supportPlus_rLabel`: the support `W⁺` of the new label is `W⁺ ∪ 𝒵`.
* `Label.RChoice.TreatsSmallOld.restrict_backgroundField_rLabel`: the background of the new label at
  the new data is the member `U_n` of the chain.
* `Label.Formation.HasOperationHistory.operation`: the new data have a history.
* `HistoryNumbers.HistoryLayerPlaquettes.of_chainNewMember`: the bound of the plaquettes of `U_n`.

## References

* Core, `prop:history-regular`(ii), `eq:layer-plaquettes-all`, `def:history`(iii), `def:density`(i),
  `def:chain-members`(iii), `lem:component-hypotheses`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes SupportField

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

namespace Label

/-! ### The bound of the plaquettes in the layers -/

/-- **The bound of the plaquettes in the layers reads the field on the bonds of `W⁺` only** (Core,
`eq:layer-plaquettes-all`). -/
theorem LayerPlaquettesLE.congr {U U' : GField G C.size} {β : ℕ → ℝ}
    (h : ℓ.LayerPlaquettesLE U β) (hU : restrict ℓ.supportPlus U = restrict ℓ.supportPlus U') :
    ℓ.LayerPlaquettesLE U' β := fun j hj x μ ν hμν hW h₁ h₂ ↦ by
  rw [← plaqDev_congr (p := (x, μ, ν)) (eqOnBondsIn_toConfig_iff.2 fun b hb ↦
    congrFun hU ⟨b, bondsIn_mono hW hb⟩)]
  exact h j hj x μ ν hμν hW h₁ h₂

/-- **The bound of the plaquettes in the layers is gauge invariant** (Core,
`eq:layer-plaquettes-all`). -/
theorem LayerPlaquettesLE.gauge {U : GField G C.size} {β : ℕ → ℝ}
    (h : ℓ.LayerPlaquettesLE U β) (u : Site C.size → G.carrier) :
    ℓ.LayerPlaquettesLE (U.gauge u) β := fun j hj x μ ν hμν hW h₁ h₂ ↦ by
  rw [plaqDev_gauge]
  exact h j hj x μ ν hμν hW h₁ h₂

/-! ### The support and the layers of the new label -/

variable {ρ : ℓ.RChoice} {P : OperationParams}

/-- **The support `W⁺` of the new label is `W⁺ ∪ 𝒵`** (Core, `def:density`(i),
`def:chain-members`): off `𝒵^{∼-2}` it lies in the old one, and `𝒵` lies in `Ω'_n`. -/
theorem RChoice.TreatsSmallOld.supportPlus_rLabel (hρ : ρ.TreatsSmallOld P)
    (hLR : 27 < C.L * C.R n) :
    (ℓ.rLabel ρ hLR).supportPlus = ℓ.chainNewSupport ρ.treated := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [chainNewSupport, supportPlus_of_ord_eq_zero _ rfl, supportPlus_of_ord_eq_zero _ rfl]
    exact (union_eq_left.2 (subset_univ _)).symm
  have hΩ (j) (hj : j ≤ n) := rLabel_Ω_of_le (ℓ := ℓ) ρ hLR hj
  refine Subset.antisymm (fun x hx ↦ ?_) (union_subset ?_ ?_)
  · by_cases hxS : x ∈ ρ.shrunkRegion
    · exact mem_union_right _ (ρ.shrunkRegion_subset_region hxS)
    · exact mem_union_left _ (hρ.supportPlus_rLabel_sdiff_subset hLR (mem_sdiff.2 ⟨hx, hxS⟩))
  · rw [supportPlus_of_one_le _ hn, supportPlus_of_one_le _ hn]
    exact CubeGrid.unionSites_mono (enlargeIter_mono (CubeGrid.inner_mono
      (subset_union_left.trans (hΩ 1 hn).ge)) 2)
  · exact (subset_union_right.trans (hΩ n le_rfl).ge).trans
      ((ℓ.rLabel ρ hLR).Ω_self_subset_supportPlus hn)

/-- **The bonds of the layers of the new label** (Core, `def:history`(iii)): a bond of the layer `i`
has an end in `𝒵` and `i = n`, or it is a bond of the layer `i` of the old label. -/
theorem RChoice.mem_layerBonds_rLabel (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n) {i : ℕ}
    (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (ℓ.rLabel ρ hLR).toDomainSeq.layerBonds i hi) :
    (i = n ∧ b ∈ C.bondsMeeting i hi ρ.region) ∨ b ∈ ℓ.toDomainSeq.layerBonds i hi := by
  have hin : i ≤ n := not_lt.1 fun h ↦ by
    rw [layerBonds_of_lt _ hi h] at hb
    exact notMem_empty _ hb
  rw [DomainSeq.layerBonds_eq_sdiff, mem_sdiff] at hb ⊢
  obtain ⟨h₁, h₂⟩ := hb
  change b ∈ C.bondsMeeting i hi ((ℓ.rLabel ρ hLR).Ω i) at h₁
  change b ∉ C.bondsMeeting i hi ((ℓ.rLabel ρ hLR).Ω (i + 1)) at h₂
  rw [rLabel_Ω_of_le ρ hLR hin, Scales.bondsMeeting_union, mem_union] at h₁
  rcases hin.eq_or_lt with rfl | hlt
  · by_cases hZ : b ∈ C.bondsMeeting i hi ρ.region
    · exact .inl ⟨rfl, hZ⟩
    · refine .inr ⟨h₁.resolve_right hZ, fun h ↦ ?_⟩
      have h0 : ℓ.toDomainSeq.Ω (i + 1) = ∅ := ℓ.Ω_of_lt _ i.lt_succ_self
      rw [h0] at h
      simp at h
  · rw [rLabel_Ω_of_le ρ hLR hlt, Scales.bondsMeeting_union, mem_union, not_or] at h₂
    exact .inr ⟨h₁.resolve_right h₂.2, h₂.1⟩

/-! ### The two descriptions of the new background -/

variable [CompactSpace G.carrier] {V : Data G C.toScales} {Vn : GField G (C.cellNum n)}

/-- **The new data formed from `V''` and from `V` agree on the bonds of the layers of the new
label** (Core, `def:chain-members`, `def:successive-sequences`(ii)): there `V'' = V`, or the new
data are `V_n`. -/
theorem RChoice.newData_chainOldData_of_mem_layerBonds {r : ℝ} {hr : G.IsLogRadius r}
    (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n) {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (ℓ.rLabel ρ hLR).toDomainSeq.layerBonds i hi) :
    ρ.newData (ℓ.chainOldData P ρ.treated hr V) Vn i b.1 b.2 = ρ.newData V Vn i b.1 b.2 := by
  have h := ρ.mem_layerBonds_rLabel hLR hi hb
  rcases eq_or_ne i n with rfl | hin
  · by_cases hZ : b ∈ C.bondsMeeting i hi ρ.region
    · rw [newData_self_of_mem hZ, newData_self_of_mem hZ]
    · rw [newData_self_of_notMem hZ, newData_self_of_notMem hZ]
      exact chainOldData_of_mem_layerBonds hi (h.resolve_left fun h ↦ hZ h.2)
  · rw [newData_of_ne hin, newData_of_ne hin]
    exact chainOldData_of_mem_layerBonds hi (h.resolve_left fun h ↦ hin h.1)

/-- **The background of the new label at the new data is the member `U_n` of the chain** (Core,
`def:density`(i), `def:chain-members`(iii)): the two sequences are equal, so are the supports, and
the data agree on the bonds of the layers. -/
theorem RChoice.TreatsSmallOld.restrict_backgroundField_rLabel {𝔟 : BoundaryParams C G}
    (hρ : ρ.TreatsSmallOld P) (hL : 28 ≤ C.L) (hn : n ≠ 0) :
    restrict (ℓ.chainNewSupport ρ.treated)
      ((ℓ.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).backgroundField 𝔟.toCubeTestParams 𝔟.𝔱
        (ρ.newData V Vn)) =
      ρ.chainNewMember 𝔟 hL hρ (ℓ.chainOldData P ρ.treated 𝔟.hr V) Vn := by
  have hLR := C.lt_L_mul_R_of_le_L hL n
  have key : (ρ.newData V Vn).EqOnLayers (ℓ.rLabel ρ hLR).toDomainSeq (ℓ.rLabel ρ hLR).supportPlus
      (ρ.newData (ℓ.chainOldData P ρ.treated 𝔟.hr V) Vn) :=
    ⟨fun i hi b hb _ _ ↦ (ρ.newData_chainOldData_of_mem_layerBonds hLR hi hb).symm⟩
  rw [chainNewMember, backgroundField_eq, background_congr _ _ key,
    background_of_ord_ne_zero _ _ hn,
    ← AreSmallOld.rLabel_toDomainSeq_eq_chainNewSeq hρ hL ρ rfl hLR, ← hρ.supportPlus_rLabel hLR,
    restrict_extend]

/-! ### The history of the new data -/

/-- **The data after an operation have a history** (Core, `def:history`(iii)): if the data `V` of
the old label have one, with `χ_n(Ω_n) ≠ 0`, the field `V_n` is `V''` off the boxes, and the tests
of the relic regions pass at it.  The bonds off `𝒵^{∼-2}` on which (iii)(b) compares the data have
no end in a box. -/
theorem Formation.HasOperationHistory.operation {H : HistoryNumbers C G} {F : ℓ.Formation}
    (hV : F.HasOperationHistory H V) (hχ : H.labelTest ℓ (V n) ≠ 0) (hLR : 27 < C.L * C.R n)
    (hρ : ρ.TreatsSmallOld (H.op n).toOperationParams)
    (hVn : ℓ.EqOffTreatedBoxes (H.op n).toOperationParams ρ.treated
      (ℓ.chainOldData (H.op n).toOperationParams ρ.treated H.cubeTest.hr V) Vn)
    (hT : H.OperationTestsPass ρ Vn) : (F.operation ρ hLR).HasOperationHistory H (ρ.newData V Vn) := by
  refine (hasOperationHistory_operation F ρ hLR _).2 ⟨⟨V, hV, hχ, fun i hi b hb ↦ ?_⟩, hρ,
    (HistoryNumbers.operationTestsPass_congr fun b hb ↦ RChoice.newData_self_of_mem hb).2 hT⟩
  obtain ⟨-, hbS⟩ := mem_sdiff.1 hb
  rcases eq_or_ne i n with rfl | hin
  · by_cases hZ : b ∈ C.bondsMeeting i hi ρ.region
    · rw [RChoice.newData_self_of_mem hZ, hVn b hZ fun h ↦ hbS (Scales.bondsMeeting_mono
        (fun x hx ↦ (mem_treatedBoxRegion.1 hx).elim fun X hX ↦
          (hρ X hX.1).treatedBox_subset_shrunkRegion hX.1 hX.2) h)]
      refine chainOldData_of_mem_layerBonds hi ?_
      rw [layerBonds_self]
      have hb' : b ∈ C.bondsMeeting i hi (ρ.region \ ρ.shrunkRegion ∪ ρ.shrunkRegion) := by
        rwa [sdiff_union_of_subset ρ.shrunkRegion_subset_region]
      rw [Scales.bondsMeeting_union, mem_union] at hb'
      exact Scales.bondsMeeting_mono hρ.region_sdiff_shrunkRegion_subset_Ω (hb'.resolve_right hbS)
    · rw [RChoice.newData_self_of_notMem hZ]
  · rw [RChoice.newData_of_ne hin]

end Label

/-- **The plaquettes of the new background in the layers of the new label** (Core,
`prop:history-regular`(ii), `eq:layer-plaquettes-all`, as used in `lem:component-hypotheses`(ii)):
let the data `V` of the label have a history with `χ_n(Ω_n) ≠ 0`, let `V_n` be `V''` off the boxes,
and let the tests of the operation pass at `V_n`, with `χ_n(Ω'_n) ≠ 0` for the new label.  Then
every gauge field `U` which continues the new background `U_n` satisfies `A_j(U) ≤ β_j`, for the
numbers `β` of `prop:history-regular`(ii). -/
theorem HistoryNumbers.HistoryLayerPlaquettes.of_chainNewMember [CompactSpace G.carrier]
    {ρ : ℓ.RChoice} {V : Data G C.toScales} {Vn : GField G (C.cellNum n)}
    {𝔫 : StageNumbers C G} {H : HistoryNumbers C G} {β : ℕ → ℝ} (hH : H.HistoryLayerPlaquettes β)
    (h𝔫 : 𝔫.toHistoryTests = H.toHistoryTests) (hL : 28 ≤ C.L) (hn : n ≠ 0) {F : ℓ.Formation}
    (hV : F.HasOperationHistory H V) (hχ : H.labelTest ℓ (V n) ≠ 0)
    (hρ : ρ.TreatsSmallOld (H.op n).toOperationParams)
    (hVn : ℓ.EqOffTreatedBoxes (H.op n).toOperationParams ρ.treated
      (ℓ.chainOldData (H.op n).toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn)
    (hT : H.OperationTestsPass ρ Vn)
    (hχ' : H.labelTest (ℓ.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)) (ρ.newData V Vn n) ≠ 0)
    {U : GField G C.size} (hU : restrict (ℓ.chainNewSupport ρ.treated) U =
      ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
        (ℓ.chainOldData (H.op n).toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn) :
    (ℓ.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).LayerPlaquettesLE U β := by
  have hLR := C.lt_L_mul_R_of_le_L hL n
  refine (hH _ (F.operation ρ hLR) _ (Nat.one_le_iff_ne_zero.2 hn)
    (hV.operation hχ hLR hρ (h𝔫 ▸ hVn) hT) hχ').congr ?_
  rw [hρ.supportPlus_rLabel, hU, ← h𝔫]
  exact hρ.restrict_backgroundField_rLabel (𝔟 := 𝔫.toBoundaryParams) hL hn

end CoreLean.WilsonLoop
