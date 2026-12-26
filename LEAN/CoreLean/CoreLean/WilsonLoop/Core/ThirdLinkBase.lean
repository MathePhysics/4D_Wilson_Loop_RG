module

public import CoreLean.WilsonLoop.Core.ChainDomains
public import CoreLean.WilsonLoop.Core.ChainHypotheses
public import CoreLean.WilsonLoop.Core.ConstraintLocality
public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.Core.LabelBackgroundLocality
public import CoreLean.WilsonLoop.Core.PrincipalConstraintLocality
public import CoreLean.WilsonLoop.Core.RegularFieldsAntitone
public import CoreLean.WilsonLoop.Core.StageData
public import CoreLean.WilsonLoop.Core.SupportMovedMinimiser
public import CoreLean.WilsonLoop.Core.SupportPlusNeighbourhood

/-!
# The base of the third link — `lem:third-link-identity`

Core, `lem:third-link-identity` (`Continuum Limit Drafts/BALABAN_CORE.tex`): the third configuration
of the chain at the new background is the background `U^{(0)}_n` of the term before the operation,
and it is a move of the second one, `U_{1,2}`, by the expansion field of the sequence *of the
label*. `U_{1,2}` is the background of the cut sequence, and it is not critical for the sequence of
the label.  This file has what the lemma says and uses of `U_{1,2}` at the sequence of the label:
membership in `𝔘(α₀)`, its averages, and its values off `Ω₁`; and the last statement of the lemma,
that the constraint field `𝔟^{(0)}_{1,2}` vanishes away from the boxes and the sets `D_j`.  The
expansion is in `Core/ThirdLinkIdentity.lean`.

## Main definitions

* `Label.AreSmallOld.labelDataOn`: the data `𝖵^{(0)}` on `W⁺`, continued by the averages of
  `U_{1,2}`.
* `Label.RChoice.ThirdLinkHyp`: the hypotheses of the lemma on the data `𝖵^{(0)}`.

## Main statements

* `Label.RChoice.ChainHyp.chainCutMember_mem_label`: `U_{1,2} ∈ 𝔘(α₀)` of the sequence of the label.
* `Label.RChoice.ChainHyp.averages_chainCutField_eq_label`: its averages are `𝖵^{(0)}` at the
  bonds of the layers of the label which do not meet the boxes and the sets `D_i`.
* `Label.RChoice.ChainHyp.principalConstraintField_label_eq_zero`: the support of `𝔟^{(0)}_{1,2}`.
* `Label.RChoice.ThirdLinkHyp.apply_eq_chainCutField`: `U^{(0)}_n = U_{1,2}` off `Ω₁`.

## Implementation notes

* **`𝖵^{(0)} = V''` on the common bonds** is part of the construction of the sequences of data
  (`def:successive-sequences`(ii)) and a field of `ThirdLinkHyp` here.  It is asked only for the
  bonds in `W⁺`, where the data are given.
* **The hypothesis (H1) for the sequence of the label** is the field `isRegularData`; (H1)–(H3) for
  the chain are `Label.RChoice.ChainHyp`.  The Core has from its context the order `n ≥ 1`, and
  `thm:minimiser` for the cut sequence (`DomainSeq.MinimiserUniquenessHyp`).
* **The exceptional bonds.**  The Core excepts the bonds of `𝖻(D_j)` (`Label.stageFineBonds`) and
  the bonds of the layer `j + 1` with an end in `D_j`.  `Label.stageDomain P X j` is empty for
  `j < h` and for `j ≥ n`, so that nothing is lost by the statement for all `j`.
* The last sentences of the lemma, the bound on the quotient for the data of the operation, belong
  to `prop:chain-regular` and are not stated here.

## References

* Core, `lem:third-link-identity`, `prop:chain-identities`(iii), `def:successive-sequences`,
  `def:chain-members`, `hyp:chain-data`–`hyp:chain-cut`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}

namespace AreSmallOld

variable {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L)
include h𝒳

/-- **`Ω''_{j+1} = Ω_{j+1} ∪ ⋃_X D_j(X)`** (Core, `def:chain-sequences`), with
the sets `D_j` of `def:successive-sequences`(iv). -/
theorem mem_chainOldΩ_succ_iff {j : ℕ} {x : Site C.size} :
    x ∈ ℓ.chainOldΩ P 𝒳 (j + 1) ↔ x ∈ ℓ.Ω (j + 1) ∨ ∃ X ∈ 𝒳, x ∈ ℓ.stageDomain P X j := by
  constructor
  · intro hx
    by_cases hxZ : x ∈ ℓ.treatedRegion 𝒳
    · obtain ⟨X, hX, hxX⟩ := mem_treatedRegion.1 hxZ
      rw [h𝒳.mem_chainOldΩ_iff hX hxX, (h𝒳 X hX).reducedΩ_eq_union_stageDomain, mem_union] at hx
      exact hx.imp_right fun h ↦ ⟨X, hX, h⟩
    · exact Or.inl ((mem_chainOldΩ_of_notMem_treatedRegion hxZ).1 hx)
  · rintro (hx | ⟨X, hX, hx⟩)
    · exact h𝒳.Ω_subset_chainOldΩ _ hx
    · rw [h𝒳.mem_chainOldΩ_iff hX (mem_inter.1 hx).1, (h𝒳 X hX).reducedΩ_eq_union_stageDomain]
      exact mem_union_right _ hx

/-- A bond of a layer of the label which does not meet the sets `D_i` is one of the old sequence. -/
theorem mem_layerBonds_chainOldSeq_of_label {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hD : ∀ X ∈ 𝒳, b ∉ C.bondsMeeting i hi (ℓ.stageDomain P X i)) :
    b ∈ (h𝒳.chainOldSeq hL).layerBonds i hi := by
  rw [DomainSeq.mem_layerBonds] at hb ⊢
  simp only [Scales.mem_bondsMeeting, not_or] at hD
  simp only [chainOldSeq_Ω, h𝒳.mem_chainOldΩ_succ_iff, not_or, not_exists, not_and]
  exact ⟨hb.1.imp (h𝒳.Ω_subset_chainOldΩ i ·) (h𝒳.Ω_subset_chainOldΩ i ·),
    ⟨hb.2.1, fun X hX ↦ (hD X hX).1⟩, hb.2.2, fun X hX ↦ (hD X hX).2⟩

/-- A bond of the old sequence with no end in `𝒲₃` is one of the cut sequence. -/
theorem mem_layerBonds_chainCutSeq_iff_of_notMem {eMc M₁ : ℕ} (hM₁ : M₁ ≤ C.L ^ eMc)
    (heMc : eMc + 2 ≤ C.eM) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∉ C.bondsMeeting i hi (ℓ.chainNbhd P 𝒳 3)) :
    b ∈ (h𝒳.chainCutSeq hL M₁ hM₁ heMc).layerBonds i hi ↔
      b ∈ (h𝒳.chainOldSeq hL).layerBonds i hi := by
  rw [Scales.mem_bondsMeeting, not_or] at hb
  refine DomainSeq.mem_layerBonds_congr fun j x _ hx ↦ ?_
  rw [chainCutSeq_Ω, chainOldSeq_Ω]
  refine h𝒳.mem_chainCutΩ_iff hL hM₁ heMc (Or.inr ?_) j
  rcases hx with rfl | rfl
  exacts [hb.1, hb.2]

/-- **At the bonds which do not meet `Ω₁` the data `𝖵^c` are the data `V''`**: such a bond with an
end in `𝒵''` has it in `X ∖ Ω_h ⊂ W_h`, so in `𝒲₁`. -/
theorem background_chainCutData_apply {G : GaugeGroup N} (hn : n ≠ 0) (V W₀ : Data G C.toScales)
    {b : Fin 4 × Site C.size} (h₀ : b.2 ∉ ℓ.Ω 1) (h₁ : b.2 + unit _ b.1 ∉ ℓ.Ω 1) :
    (ℓ.chainCutData P 𝒳 V W₀).background b.1 b.2 = V.background b.1 b.2 := by
  rw [Data.background_apply, Data.background_apply]
  refine chainCutData_of_notMem_of_notMem (Nat.zero_le _)
    (fun h ↦ hn (mem_chainBoxBonds.1 h).1.symm) fun h ↦ ?_
  obtain ⟨-, h, h'⟩ := mem_chainCutTrivialBonds.1 h
  have hsub {x : Site C.size} (hx : x ∉ ℓ.Ω 1) (hxZ : x ∈ ℓ.chainReducedRegion P 𝒳) :
      x ∈ ℓ.chainNbhd P 𝒳 1 := by
    obtain ⟨X, hX, hxX⟩ := mem_chainReducedRegion.1 hxZ
    have hX' := h𝒳 X hX
    exact mem_chainNbhd.2 ⟨X, hX, oldNbhd_mono (Nat.zero_le 1) (hX'.sdiff_Ω_oldOrder_subset
      (mem_sdiff.2 ⟨hX'.reducedRegion_subset_unionSites _ hxX,
        fun h ↦ hx (ℓ.toDomainSeq.Ω_anti hX'.isActive.one_le_oldOrder h)⟩))⟩
  rw [Scales.mem_bondsMeeting_zero_cast_iff] at h h'
  exact h' (h.imp (hsub h₀) (hsub h₁))

end AreSmallOld

/-! ### The configuration `U_{1,2}` at the sequence of the label -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}

/-- **The data `𝖵^{(0)}` on `W⁺`**, continued by the averages of `U_{1,2}`.  The rows of the
expansion field are read at all bonds of the layers, and the source gives `𝖵^{(0)}` on `W⁺` only:
off the bonds of `W⁺` these data are the averages of the base `U_{1,2}`, so that the rows of
`𝔟^{(0)}_{1,2}` vanish there. -/
def AreSmallOld.labelDataOn {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
    (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (V W₀ V₀ : Data G C.toScales) : Data G C.toScales :=
  Data.piecewise (fun i hi ↦ C.bondsWithin i hi ℓ.supportPlus) V₀
    (Data.averages 𝔟.hr (h𝒳.chainCutField 𝔟 hL V W₀))

/-- **The hypotheses of `lem:third-link-identity`** on the data `V₀ = 𝖵^{(0)}` of the label, beyond
(H1)–(H3). -/
structure RChoice.ThirdLinkHyp [NeZero N] {ρ : ℓ.RChoice} (hρ : ρ.TreatsSmallOld P)
    (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (ε₁ α₀ α₁ : ℝ) (V W₀ V₀ : Data G C.toScales) :
    Prop where
  /-- `𝖵^{(0)} = V''` on the bonds common to the layers of the label and of the old sequence
  (`def:successive-sequences`(ii)). -/
  data_eq : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
    b ∈ (hρ.chainOldSeq hL).layerBonds i hi → b ∈ C.bondsWithin i hi ℓ.supportPlus →
      V₀ i b.1 b.2 = V i b.1 b.2
  /-- (H1) for the sequence of the label and its data. -/
  isRegularData : IsRegularData 𝔟.hr ℓ.toDomainSeq ℓ.supportPlus V₀ ε₁
  /-- `U^{(0)}_n ∈ 𝔘(α₀)` of the sequence of the label, on its support. -/
  background_mem : ℓ.background 𝔟.toCubeTestParams 𝔟.𝔱 V₀ ∈
    regularFields ℓ.toDomainSeq ℓ.supportPlus 𝔟.hG α₀
  /-- `‖𝖵^{(0)}(c) 𝖵^{(0)}_{1,2}(c)⁻¹ - 1‖ ≤ α₁` on the bonds of the layers. -/
  norm_sub_one_le : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
    b ∈ C.bondsWithin i hi ℓ.supportPlus →
      ‖(((V₀ i b.1 b.2 * (Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀) i b.1 b.2)⁻¹ :
        G.carrier) : GLN) : Mat) - 1‖ ≤ α₁

variable [NeZero N] {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L}
  {Kd : BackgroundFieldNumbers} {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ}
  {V W₀ V₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)} {B₃ B₃' : ℝ}

/-- **`U_{1,2} ∈ 𝔘_{W⁺}(α₀)` of the sequence of the label** (Core, the proof of
`lem:third-link-identity`): by (H3) it lies in that set of the old sequence, and `Ω_i ⊆ Ω''_i`. -/
theorem RChoice.ChainHyp.chainCutMember_mem_label
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) :
    hρ.chainCutMember 𝔟 hL V W₀ ∈ regularFields ℓ.toDomainSeq ℓ.supportPlus 𝔟.hG α₀ :=
  DomainSeq.regularFields_subset_of_Ω_subset (hρ.chainOldSeq hL) ℓ.toDomainSeq
    hρ.Ω_subset_chainOldΩ _ _ _ H.chainCutMember_mem

/-- **The averages of `U_{1,2}` are `𝖵^{(0)}`** at the bonds of the layers of the label which have
no end in `Λ_𝒳` and none in the sets `D_i` (Core, the proof of `lem:third-link-identity`): there the
label, the old sequence, and the cut sequence have the same layers, and `𝖵^c = V'' = 𝖵^{(0)}`. -/
theorem RChoice.ChainHyp.averages_chainCutField_eq_label
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀)
    (HUc : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃')
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi) (hbW : b ∈ C.bondsWithin i hi ℓ.supportPlus)
    (hΛ : b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P ρ.treated))
    (hD : ∀ X ∈ ρ.treated, b ∉ C.bondsMeeting i hi (ℓ.stageDomain P X i)) :
    V₀ i b.1 b.2 = Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀) i b.1 b.2 := by
  have hold := hρ.mem_layerBonds_chainOldSeq_of_label hL hb hD
  have hcut := (hρ.mem_layerBonds_chainCutSeq_iff_of_notMem hL 𝔟.M₁_le 𝔟.eMc_add_two_le
    fun h ↦ hΛ (Scales.bondsMeeting_mono (hρ.chainNbhd_three_subset_chainReducedRegion.trans
      hρ.chainReducedRegion_subset_treatedBoxRegion) h)).2 hold
  rw [H.averages_chainCutField_of_mem_chainCutSeq HUc hi hcut hbW, hρ.chainCutData_of_notMem hi hΛ,
    H₀.data_eq i hi b hb hold hbW]

/-- **`lem:third-link-identity`**, the last statement (Core): `𝔟^{(0)}_{1,2} = 𝖻(𝖵^{(0)},
𝖵^{(0)}_{1,2})` vanishes at the bonds of the layers of the label which have no end in `Λ_𝒳` and are
not bonds of a set `𝖻(D_i)` of a component, except those of the layer `j + 1` with an end in
`D_j`. -/
theorem RChoice.ChainHyp.principalConstraintField_label_eq_zero
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀)
    (HUc : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃')
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi) (hbW : b ∈ C.bondsWithin i hi ℓ.supportPlus)
    (hΛ : b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P ρ.treated))
    (hD : ∀ X ∈ ρ.treated, ∀ hin : i < n, b ∉ ℓ.stageFineBonds P X i hin)
    (hD' : ∀ X ∈ ρ.treated, ∀ j, i = j + 1 → b ∉ C.bondsMeeting i hi (ℓ.stageDomain P X j)) :
    RetainedGauge.principalConstraintField ℓ.toDomainSeq.toSeqDom (V₀.toLayer ℓ.toDomainSeq)
      ((Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀)).toLayer ℓ.toDomainSeq)
      (ℓ.toDomainSeq.toLBond hi b hb) = 0 := by
  have hin : i ≤ n := by
    by_contra! h
    exact ℓ.toDomainSeq.notMem_layerBonds_of_lt (ℓ.Ω_of_lt _ (Nat.lt_succ_self n)) hi h b hb
  refine DomainSeq.principalConstraintField_toLayer_eq_zero hi hb
    (H.averages_chainCutField_eq_label H₀ HUc hi hb hbW hΛ fun X hX hbX ↦ ?_) ?_
  · rcases hin.lt_or_eq with hin | rfl
    · refine hD X hX hin (mem_stageFineBonds.2 ⟨hbX, fun h ↦ ?_⟩)
      have := (DomainSeq.mem_layerBonds _).1 hb
      rcases Scales.mem_bondsMeeting.1 h with h | h
      exacts [this.2.1 h, this.2.2 h]
    · simp [stageDomain, reducedΩ_of_gt (Nat.lt_succ_self i)] at hbX
  rintro j rfl c hc q hq hqΩ h₀ h₁
  -- the block of an end `q` of `b` misses a union of cells which `b` does not meet
  have hmiss {Y : Finset (Site C.size)} (hY : (C.cells (j + 1) hi).IsUnion Y)
      (hbY : b ∉ C.bondsMeeting (j + 1) hi Y) : c ∉ C.bondsMeeting j (by omega) Y := by
    have hqY : (C.cells (j + 1) hi).centre q ∉ Y := fun h ↦ hbY <| Scales.mem_bondsMeeting.2 <| by
      rcases hq with rfl | rfl
      exacts [Or.inl h, Or.inr h]
    have hd := (hY.sites_subset_or_disjoint q).resolve_left
      fun h ↦ hqY ((hY.centre_mem_iff q).2 h)
    rw [Scales.mem_bondsMeeting, not_or]
    exact ⟨disjoint_left.1 hd h₀, disjoint_left.1 hd h₁⟩
  have hqW : (C.cells (j + 1) hi).sites q ⊆ ℓ.supportPlus := by
    refine Subset.trans (fun x hx ↦ ?_) (ℓ.containsLayerBlocks_supportPlus _ hi b hb
      (Scales.mem_bondsWithin.1 hbW).1 (Scales.mem_bondsWithin.1 hbW).2)
    rw [Scales.mem_bondCells, CubeGrid.mem_sites.1 hx]
    exact hq
  have hd : (C.cells (j + 1) hi).side ∣ (C.pi n ℓ.ord_le).side :=
    Scales.grid_side_dvd _ _ (by omega)
  refine H.averages_chainCutField_eq_label H₀ HUc _ hc (Scales.mem_bondsWithin.2 ⟨hqW h₀, hqW h₁⟩)
    (hmiss ?_ hΛ) fun X hX ↦ hmiss ?_ (hD' X hX j rfl)
  · exact .biUnion fun X hX ↦ (hρ X hX).isUnion_treatedBox.of_dvd hd
  · exact (CubeGrid.isUnion_unionSites (g := C.pi n ℓ.ord_le) X |>.of_dvd hd).inter
      ((((hρ X hX).isUnion_reducedΩ hi).sdiff (ℓ.toDomainSeq.isUnion _ hi)).of_dvd
        (CubeSystem.cells_side_dvd_pi hi))

/-- **The background of the label and `U_{1,2}` agree at the bonds of `W⁺` which do not meet
`Ω₁`** (Core, the proof of `lem:third-link-identity`: "both configurations are their data, and the
two sets of data agree"). -/
theorem RChoice.ThirdLinkHyp.apply_eq_chainCutField (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀)
    (hn : n ≠ 0)
    (HUc : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃')
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    {U : SupportField G ℓ.supportPlus}
    (hU : U ∈ fieldsWithData 𝔟.hr ℓ.toDomainSeq ℓ.supportPlus V₀)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn ℓ.supportPlus) (h₀ : b.2 ∉ ℓ.Ω 1)
    (h₁ : b.2 + unit _ b.1 ∉ ℓ.Ω 1) : U ⟨b, hb⟩ = hρ.chainCutField 𝔟 hL V W₀ b.1 b.2 := by
  have hsub := hρ.chainCutSeq_Ω_one_subset hL 𝔟.M₁_le 𝔟.eMc_add_two_le
  rw [← SupportField.extend_of_mem V₀.background U hb,
    extend_background_apply_of_notMem_Ω_one hU h₀ h₁, AreSmallOld.chainCutField,
    extend_background_apply_of_notMem_Ω_one (H.isMinimal_chainCutMember HUc).1.2
      (fun h ↦ h₀ (hsub h)) (fun h ↦ h₁ (hsub h)), hρ.background_chainCutData_apply hn V W₀ h₀ h₁,
    Data.background_apply, Data.background_apply]
  refine H₀.data_eq 0 (Nat.zero_le _) (b.1, b.2.cast C.cellNum_zero.symm)
    (DomainSeq.mem_layerBonds_zero_cast_iff.2 ⟨h₀, h₁⟩)
    (DomainSeq.mem_layerBonds_zero_cast_iff.2 ?_) (Scales.mem_bondsWithin.2 ?_)
  · rw [AreSmallOld.chainOldSeq_Ω, hρ.chainOldΩ_one]
    exact ⟨h₀, h₁⟩
  · exact (mem_bondsIn.1 hb).imp (congrArg (· ∈ ℓ.supportPlus) (C.centre_cells_zero_cast b.2)).mpr
      (congrArg (· ∈ ℓ.supportPlus) (C.centre_cells_zero_cast_add_unit b.2 b.1)).mpr

end Label

end WilsonLoop

end CoreLean
