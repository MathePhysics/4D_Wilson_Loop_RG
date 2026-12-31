module

public import CoreLean.WilsonLoop.Core.BoxCentreChange
public import CoreLean.WilsonLoop.Core.ChainLabelData
public import CoreLean.WilsonLoop.Core.ChainOnDomains
public import CoreLean.WilsonLoop.Core.LumpedOscillationMove
public import CoreLean.WilsonLoop.Core.StageOuterComparison

/-!
# The data of the third link next to the old region

Core, the proof of `prop:third-inside`: inside `W_h^{∼3}` a bond of a layer of the label either has an end in `W_h^{∼1}`, where the data of the third configuration and of its centre are the field of the term, or it is a bond of the layer `h` of `𝐁₀`, where both are those of the last
stage, because the stages change the data on the sets `𝖻(D_j)` only, which lie outside `W_h^{∼3}`.

* `Label.IsSmallOld.inside_cases`: the bonds inside `W_h^{∼3}` with no end in `W_h^{∼1}`.
* `Label.AreSmallOld.thirdLink_data_inside`: the data of the centre there.
* `Label.AreSmallOld.norm_centredRows_inside`: the rows of the data there.
* `Label.AreSmallOld.isBoxHalfRegular_chainOf`: the test of the half box for the field of the chain.
* `HasSupportMovedMinimiser.exists_isCentredMinimiserDefined_thirdLink`: the third configuration is defined.
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Label Cubes Blocks RetainedVariational SequenceIndex

namespace Label

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}

/-- **The bonds inside `W_h^{∼3}`** (Core, the proof of `prop:third-inside`): a bond of a layer of the label with both ends in `W_h^{∼3}` and no end in `W_h^{∼1}` has the layer `h`, it is a bond of `𝐁₀` and of the last stage, and the recursion of the stages leaves the data there. -/
theorem IsSmallOld.inside_cases [NeZero N] {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hb₃ : b ∈ C.bondsWithin i hi (ℓ.oldNbhd X (P.oldOrder n) 3)) (hb₁ : b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    i = P.oldOrder n ∧ b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi ∧ b ∈ hX.boxBonds hL i hi ∧ b ∈ C.bondsWithin i hi (ℓ.componentInterior X) ∧
      (∀ (Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG) (W : ComplexData N C.toScales) (A : StageForms N C n P.toOperationParams), hX.pairLabelData hL 𝔫 Z W A 0 i b.1 b.2 = W i b.1 b.2) ∧
      ∀ (W : Data G C.toScales) (A : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG), hX.realLabelData hL 𝔫 W A 0 i b.1 b.2 = W i b.1 b.2 := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb₃
  have hin := hX.oldOrder_lt
  have hI : b ∈ C.bondsWithin i hi (ℓ.componentInterior X) := Scales.bondsWithin_mono (hX.oldNbhd_subset_componentInterior (j := P.oldOrder n) (m := 3) (k := 1) le_rfl hin (by norm_num)) hb₃
  have hs := hX.mem_layerBonds_stageLocalSeq_zero hL 𝔫 hb hI
  obtain rfl := hX.eq_oldOrder_of_mem_layerBonds_stageLocalSeq_zero hL 𝔫 hs (oldNbhd_mono (by norm_num) h₁) hb₁
  have hw : b ∈ C.bondsWithin (P.oldOrder n) hi (ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1) := by
    rw [Scales.mem_bondsMeeting, not_or] at hb₁
    exact Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨h₁, hb₁.1⟩, mem_sdiff.2 ⟨h₂, hb₁.2⟩⟩
  obtain ⟨hl, hB⟩ := hX.mem_layerBonds_and_mem_boxBonds_of_mem_bondsWithin_sdiff hL 𝔫 hw
  have hD {x : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) : x ∉ ℓ.stageDomain P.toOperationParams X (P.oldOrder n) := fun h ↦ by
    have h₃ := (mem_sdiff.1 (mem_inter.1 h).2).1
    refine (mem_reducedΩ_iff_of_mem_unionSites (Nat.lt_add_one _) (hX.oldNbhd_subset_unionSites le_rfl hin (by norm_num) hx)).1 h₃ ?_
    rwa [hX.reducedRegion_oldOrder_add_one]
  have hfine : ∀ m' (hm' : P.oldOrder n + m' < n) (e : P.oldOrder n = P.oldOrder n + m'), (b.1, b.2.cast (congrArg C.cellNum e)) ∉ ℓ.stageFineBonds P.toOperationParams X (P.oldOrder n + m') hm' := by
    intro m' hm' e hmem
    obtain rfl : m' = 0 := by omega
    exact (Scales.mem_bondsMeeting.1 (mem_sdiff.1 hmem).1).elim (hD h₁) (hD h₂)
  exact ⟨rfl, hl, hB, hI, fun Z W A ↦ (hX.pairLabelData_apply_of_forall_notMem hL 𝔫 Z W A (Nat.zero_le _) hi hs hfine).2, fun W A ↦ hX.realLabelData_apply_of_forall_notMem hL 𝔫 W A 0 hfine⟩

/-- **The bonds of the layer `h` around `W_h^{∼1}`**: a bond of `T^{(h)}` with its cells in `W_h^{∼3} ∖ W_h^{∼1}` is a bond of the layer `h` of the label. -/
theorem IsSmallOld.mem_layerBonds_inside {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {hh : P.oldOrder n ≤ C.k} {b : Fin 4 × Site (C.cellNum (P.oldOrder n))}
    (hb : C.bondCells hh b ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1) :
    b ∈ ℓ.toDomainSeq.layerBonds (P.oldOrder n) hh ∧ b ∈ C.bondsWithin (P.oldOrder n) hh (ℓ.oldNbhd X (P.oldOrder n) 3) ∧ b ∉ C.bondsMeeting (P.oldOrder n) hh (ℓ.oldNbhd X (P.oldOrder n) 1) := by
  obtain ⟨h₁, h₁'⟩ := mem_sdiff.1 (hb (C.centre_mem_bondCells_left hh b))
  obtain ⟨h₂, h₂'⟩ := mem_sdiff.1 (hb (C.centre_mem_bondCells_right hh b))
  have hmem {x : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 3) (hx' : x ∉ ℓ.oldNbhd X (P.oldOrder n) 1) : x ∈ ℓ.Ω (P.oldOrder n) :=
    hX.stageLocalSeq_zero_Ω_subset hL 𝔫 _ (hX.mem_stageLocalSeq_zero_Ω hL 𝔫 le_rfl hX.oldOrder_lt (oldNbhd_mono (by norm_num) hx) fun h ↦ hx' (oldNbhd_mono (by norm_num) h))
  exact ⟨(DomainSeq.mem_layerBonds _).2 ⟨Or.inl (hmem h₁ h₁'), hX.notMem_Ω_of_mem_oldNbhd_three h₁, hX.notMem_Ω_of_mem_oldNbhd_three h₂⟩, Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩, fun h ↦ (Scales.mem_bondsMeeting.1 h).elim h₁' h₂'⟩

namespace AreSmallOld

variable [NeZero N] {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx} {Y : Finset (Site C.size)} {Z : ℓ.ChainCentre G} {A : ℓ.ChainArguments N}

omit [CompactSpace G.carrier] [NeZero N] in
/-- A bond in the interior of `X` with no end in `W_h^{∼1}` has none in the neighbourhoods of the other components. -/
theorem notMem_chainNbhd_inside (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hX : X ∈ 𝒳) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hI : b ∈ C.bondsWithin i hi (ℓ.componentInterior X))
    (hb₁ : b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) : b ∉ C.bondsMeeting i hi (ℓ.chainNbhd P.toOperationParams (ℓ.componentsIn 𝒳 Y) 1) := fun h ↦ by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hI
  have key {x : Site C.size} (hx : x ∈ ℓ.componentInterior X) (h : x ∈ ℓ.chainNbhd P.toOperationParams (ℓ.componentsIn 𝒳 Y) 1) : x ∈ ℓ.oldNbhd X (P.oldOrder n) 1 := by
    obtain ⟨X', hX', hx'⟩ := mem_chainNbhd.1 h
    exact (h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (q := 1) (by norm_num) (componentInterior_subset X hx)).1 (mem_chainNbhd.2 ⟨X', (mem_componentsIn.1 hX').1, hx'⟩)
  exact hb₁ (Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 h).imp (key h₁) (key h₂)))

/-- **The data of the centre inside `W_h^{∼3}`** (Core, the proof of `prop:third-inside`, `def:chain-pair`(i)): on a bond of a layer of the label with both ends in `W_h^{∼3}` and no end in `W_h^{∼1}` they are those of the centre of the component. -/
theorem thirdLink_data_inside (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (hX : X ∈ 𝒳) (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y) {ZX : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
    (hZ : Z.labelData X = (h𝒳 X hX).realLabelData hL 𝔫 ZX.data ZX.coord 0) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hb₃ : b ∈ C.bondsWithin i hi (ℓ.oldNbhd X (P.oldOrder n) 3)) (hb₁ : b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y Z).data i b.1 b.2 = ZX.data i b.1 b.2 := by
  obtain ⟨-, -, -, hI, -, hr⟩ := (h𝒳 X hX).inside_cases hL 𝔫 hb hb₃ hb₁
  have hX' : X ∈ ℓ.componentsIn 𝒳 Y := mem_componentsIn.2 ⟨hX, hXY⟩
  have hF := h𝒳.notMem_chainNbhd_inside (Y := Y) hX hI hb₁
  refine (Data.piecewise_apply_of_mem hi hb).trans ?_
  rw [ChainCentre.realLabelData, h𝒳.gluedLabelData_of_mem_componentInterior hX' hF hI, hZ]
  exact hr ZX.data ZX.coord

/-- **The rows of the data inside `W_h^{∼3}`** (Core, the proof of `prop:third-inside`, "The first identity"): let the data of the label in `X ⊆ Y` at the pair and at the centre be those of the recursion of the stages, from the data `Wd` of the last stage and from those of the centre `Z_X`, and let `Wd` be a
move of the data of `Z_X` by at most `b₀` on the bonds of the layer `h` in `W_h^{∼3} ∖ W_h^{∼1}`.  Then the rows of the data of the third link about its centre are at most `b₀` at the bonds which start in `W_h^{∼3}` at a distance of at least `MR_{h+1}a_{h+1}/16` from its complement. -/
theorem norm_centredRows_inside (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (hX : X ∈ 𝒳) (hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y) {ZX : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG} {Wd : ComplexData N C.toScales}
    {Af : StageForms N C n P.toOperationParams} (hA : A.labelData X = (h𝒳 X hX).pairLabelData hL 𝔫 ZX Wd Af 0) (hZ : Z.labelData X = (h𝒳 X hX).realLabelData hL 𝔫 ZX.data ZX.coord 0) {b₀ : ℝ} (hb₀ : 0 ≤ b₀) (hb₂ : b₀ < Real.log 2)
    (hmove : ∀ (hh : P.oldOrder n ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL (P.oldOrder n) hh, b ∈ ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).layerBonds (P.oldOrder n) hh → b ∈ C.bondsWithin (P.oldOrder n) hh (ℓ.oldNbhd X (P.oldOrder n) 3) →
      G.IsMoveOn {b} (ZX.data.toComplex (P.oldOrder n)) b₀ (Wd (P.oldOrder n))) (W : Finset (Site C.size)) (H : Form1 N C.size) (U : Config N C.size) (c : LBond (ℓ.labelSeqOn 𝔫.toBoundaryParams Y).toSeqDom)
    (hc : (ℓ.labelSeqOn 𝔫.toBoundaryParams Y).lbondCentre c ∈ ℓ.thirdInsideSites P.toOperationParams X 16) :
    ‖(ℓ.labelSeqOn 𝔫.toBoundaryParams Y).centredRows W (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y Z) (ℓ.toDomainSeq.linkData (Z.pairLabelData P.toOperationParams 𝒳 A Y) H U) c‖ ≤ b₀ := by
  have hx := h𝒳 X hX
  have hin := hx.oldOrder_lt
  have hs₀ : c.scale ≤ C.k := c.2.1
  obtain ⟨hc₃, hfar⟩ := mem_filter.1 hc
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 × Site (C.cellNum c.scale), b = (c.1.2.2, (ℓ.labelSeqOn 𝔫.toBoundaryParams Y).lbondSite c) := ⟨_, rfl⟩
  have hc₃' : (C.cells c.scale hs₀).centre b.2 ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := by
    rw [hb]
    exact hc₃
  have hlabel : b ∈ ℓ.toDomainSeq.layerBonds c.scale hs₀ := hx.mem_layerBonds_of_labelSeqOn hL hXY (hb ▸ (ℓ.labelSeqOn 𝔫.toBoundaryParams Y).mem_layerBonds_lbondSite c) (Scales.mem_bondsMeeting.2 (.inl hc₃'))
  refine DomainSeq.norm_centredRows_le hb₀ hb₂ c ?_
  rw [← hb]
  intro b' hb'
  rw [mem_singleton.1 hb', DomainSeq.linkData_of_mem hs₀ hlabel]
  have hX' : X ∈ ℓ.componentsIn 𝒳 Y := mem_componentsIn.2 ⟨hX, hXY⟩
  by_cases hb₁ : b ∈ C.bondsMeeting c.scale hs₀ (ℓ.oldNbhd X (P.oldOrder n) 1)
  · have hF : b ∈ C.bondsMeeting c.scale hs₀ (ℓ.chainNbhd P.toOperationParams (ℓ.componentsIn 𝒳 Y) 1) := Scales.bondsMeeting_mono (fun _ hx ↦ mem_chainNbhd.2 ⟨X, hX', hx⟩) hb₁
    have e₁ : (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y Z).data c.scale b.1 b.2 = Z.oldField c.scale b.1 b.2 := (Data.piecewise_apply_of_mem hs₀ hlabel).trans (gluedLabelData_of_mem_chainNbhd hF)
    have e₂ : Z.pairLabelData P.toOperationParams 𝒳 A Y c.scale b.1 b.2 = Z.oldField.toComplex c.scale b.1 b.2 := gluedLabelData_of_mem_chainNbhd hF
    refine ⟨0, (G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem, norm_zero.trans_le hb₀, ?_⟩
    rw [smul_zero, expU_zero, one_mul, e₂, Data.toComplex_apply, Data.toComplex_apply, e₁]
  -- both ends lie in `W_h^{∼3}`
  have hle : c.scale ≤ P.oldOrder n + 1 := by
    by_contra! h
    exact hx.notMem_Ω_of_mem_oldNbhd_three hc₃' (ℓ.toDomainSeq.Ω_anti (show P.oldOrder n + 1 ≤ c.scale - 1 by omega) (ℓ.toDomainSeq.bondCells_subset_Ω_pred C.two_mul_L_le_mul_pow_eM hs₀ hlabel (C.centre_mem_bondCells_left hs₀ b)))
  have hI : b ∈ C.bondsWithin c.scale hs₀ (ℓ.componentInterior X) :=
    Scales.bondsWithin_mono (hx.oldNbhd_subset_componentInterior (k := 1) le_rfl hin (by norm_num)) (bondsMeeting_oldNbhd_subset_bondsWithin hs₀ hle 3 (Scales.mem_bondsMeeting.2 (.inl hc₃')))
  have hs : c.scale = P.oldOrder n := hx.eq_oldOrder_of_mem_layerBonds_stageLocalSeq_zero hL 𝔫 (hx.mem_layerBonds_stageLocalSeq_zero hL 𝔫 hlabel hI) (oldNbhd_mono (by norm_num) hc₃') hb₁
  have hb₃ : b ∈ C.bondsWithin c.scale hs₀ (ℓ.oldNbhd X (P.oldOrder n) 3) := by
    refine Scales.mem_bondsWithin.2 ⟨hc₃', ?_⟩
    by_contra h
    have hfar' : ∀ y ∉ ℓ.oldNbhd X (P.oldOrder n) 3, C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤ 16 * dinf ((C.cells c.scale hs₀).centre b.2) y := by
      rw [hb]
      exact hfar
    have h₁ := hfar' _ h
    have h₂ := Scales.dinf_le_two_mul_of_mem_bondCells (hp := hs₀) (C.centre_mem_bondCells_left hs₀ b) (C.centre_mem_bondCells_right hs₀ b)
    have h₃ := C.two_mul_pow_mul_pow_le_M_mul_R_mul_pow (e := 1) (show 1 < C.eM by have := 𝔫.eMc_add_two_le; omega) (P.oldOrder n + 1) (P.oldOrder n + 1)
    rw [pow_one] at h₃
    have h₄ : C.L ^ (P.oldOrder n + 1) = C.L ^ P.oldOrder n * C.L := pow_succ _ _
    have h₅ : 28 * C.L ^ P.oldOrder n ≤ C.L ^ (P.oldOrder n + 1) := by
      rw [h₄, mul_comm]
      exact Nat.mul_le_mul_left _ hL
    have h₆ : 0 < C.L ^ P.oldOrder n := pow_pos C.L_pos _
    have h₂' : C.L ^ c.scale = C.L ^ P.oldOrder n := congrArg (C.L ^ ·) hs
    rw [h₂'] at h₂
    have h₇ : 2 * (28 * C.L ^ (P.oldOrder n + 1)) ≤ 2 * C.L * C.L ^ (P.oldOrder n + 1) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hL)
    have h₈ : C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤ 16 * (2 * C.L ^ P.oldOrder n) := h₁.trans (Nat.mul_le_mul_left _ h₂)
    omega
  obtain ⟨-, hl, hB, -, hr, -⟩ := hx.inside_cases hL 𝔫 hlabel hb₃ hb₁
  have e₂ : Z.pairLabelData P.toOperationParams 𝒳 A Y c.scale b.1 b.2 = Wd c.scale b.1 b.2 := by
    rw [ChainCentre.pairLabelData, h𝒳.gluedLabelData_of_mem_componentInterior hX' (h𝒳.notMem_chainNbhd_inside hX hI hb₁) hI, hA]
    exact hr ZX Wd Af
  rw [e₂, Data.toComplex_apply, h𝒳.thirdLink_data_inside hL 𝔫 hX hXY hZ hlabel hb₃ hb₁]
  have hmv : ∀ i (hi : i ≤ C.k), i = P.oldOrder n → ∀ b ∈ hx.boxBonds hL i hi, b ∈ (hx.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi → b ∈ C.bondsWithin i hi (ℓ.oldNbhd X (P.oldOrder n) 3) → G.IsMoveOn {b} (ZX.data.toComplex i) b₀ (Wd i) := by
    rintro _ hi rfl
    exact hmove hi
  exact hmv c.scale hs₀ hs b hB hl hb₃ b (mem_singleton_self b)

omit [NeZero N] in
/-- **The test of the half box for the field of the chain** (Core, `def:box-fluctuation`(v), `def:chain-pair`(i)): near a component the field of the chain is that of the component, and the test reads it on the bonds with an end in `W_h^{∼1}` of the layers `i ≤ h` only. -/
theorem isBoxHalfRegular_chainOf (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) {𝔫 : StageNumbers C G} (hX : X ∈ 𝒳) {hG : G.LieInput} {𝒵 : ℓ.BodyCentre P.toOperationParams G hG} {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
    (h : ℓ.IsBoxHalfRegular P X 𝔫 (f X).old) : ℓ.IsBoxHalfRegular P X 𝔫 (𝒵.chainOf 𝒳 f).oldField := by
  have hin := (h𝒳 X hX).oldOrder_lt
  have key {a : ℝ} : IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X) (ℓ.boxHalfData P X (f X).old) a → IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X) (ℓ.boxHalfData P X (𝒵.chainOf 𝒳 f).oldField) a := by
    refine (isRegularData_congr_of_forall_le (n := P.oldOrder n) (fun i hi ↦ ?_) (ℓ.boxHalfSeq_Ω_succ_oldOrder P X 𝔫)).1
    funext μ y
    have hik : i ≤ C.k := (hi.trans hin.le).trans ℓ.ord_le
    by_cases hb : (μ, y) ∈ C.bondsMeeting i hik (ℓ.oldNbhd X (P.oldOrder n) 1)
    · rw [boxHalfData_of_mem hik hb, boxHalfData_of_mem hik hb]
      exact (BodyCentre.chainOf_oldField h𝒳 hX (hi.trans hin.le) (hi := hik) (Scales.bondsMeeting_mono ((h𝒳 X hX).oldNbhd_subset_unionSites le_rfl hin (by norm_num)) hb)).symm
    · rw [boxHalfData_of_notMem hik hb, boxHalfData_of_notMem hik hb]
  exact ⟨key h.1, key h.2⟩

end AreSmallOld

end Label

/-- **The third configuration is defined** (Core, `prop:third-configuration`, the first statement): there are `c > 0` and `ϱ`, depending on the numbers of `thm:minimiser` and `thm:background-field` only, such that for `M_c ≥ ϱ` the minimiser of the third link about a centre which is regular with a constant `ε ≤ c` is defined at all data
which are a move of those of the centre by at most `ε`. -/
theorem HasSupportMovedMinimiser.exists_isCentredMinimiserDefined_thirdLink {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c ϱ : ℝ, 0 < c ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C : CubeSystem⦄ (_ : 28 ≤ C.L) ⦃𝔫 : StageNumbers C G⦄, 𝔫.MinimiserSetting K hr hG eMc → ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄ ⦃𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)⦄
      (_ : ℓ.AreSmallOld P.toOperationParams 𝒳) ⦃Y₁ : Finset (Site C.size)⦄, (∃ hg, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) → ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c →
      IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport) (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z) →
      ∀ ⦃V : ComplexData N C.toScales⦄, (∀ i (hi : i ≤ C.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).layerBonds i hi ∩ C.bondsWithin i hi (Y₁ ∩ ℓ.linkSupport)) ((ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z).data.toComplex i) ε (V i)) →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentredMinimiserDefined 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport) 𝔫.cubeTest.a₀v (ℓ.thirdLink P.toOperationParams 𝒳 𝔫.toBoundaryParams Y₁ Z) V := by
  obtain ⟨c, C₁, ϱ, hc, -, H⟩ := hS.exists_isMinimiserPolydisc hK
  refine ⟨c, ϱ, hc, ?_⟩
  intro eMc hMc hϱ C hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 Y₁ ⟨hg, hY⟩ Z ε hε hεc hreg hcen V hV
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  obtain ⟨W, hW⟩ := (show 𝔫.toBoundaryParams.IsOfMinimiser K from ⟨h𝔫.cubeTest_eq, hMc⟩).exists_support_labelSeqOn_linkSupport (ℓ := ℓ) (hg := hg) hY
  rw [h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hcen
  rw [h𝔫.a₀v_eq]
  have hmT : 2 ≤ C.mT := by
    have h₁ := 𝔫.eMc_add_two_le
    have h₂ := C.eM_le_mT
    omega
  have hpow : (C.L : ℝ) ^ 𝔫.cubeTest.eMc ≤ ((27 * C.L ^ 𝔫.toBoundaryParams.eMc : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left (C.L ^ 𝔫.cubeTest.eMc) (by norm_num : 0 < 27)
  have h := H (S := C.toScales) hmT (D := ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (h𝔫.fits le_rfl (by norm_num) _) (hϱ.trans hpow) hMc le_rfl W hε hεc (hW ▸ hreg) (hW ▸ hcen) hε (le_mul_of_one_le_left hε Kd.one_le_Cd)
  rw [hW] at h
  exact h.defined fun i hi ↦ hcen.data_eq.symm ▸ hV i hi

end CoreLean.WilsonLoop

end
