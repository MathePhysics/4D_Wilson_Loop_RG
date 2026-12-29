module

public import CoreLean.WilsonLoop.Core.ChainCutRegular
public import CoreLean.WilsonLoop.Core.ChainCutRegularData
public import CoreLean.WilsonLoop.Core.SupportMovedMinimiser

/-!
# The inner configuration in the units of the old sequence (`lem:inner-regular`)

The third field of the chain is formed at a pair whose configuration is, outside the outer region
`𝒴`, the configuration `U₂` of the fields of the term: the minimal configuration of the inner part
of the cut sequence, for the data which are the fields of the term on the bonds with an end in `𝒲₁`
and `1` on the others.  By the convention after `def:successive-sequences` its support is
`𝒲₂ ∩ W⁺`, and it is continued by its data of layer zero, which are `1` outside `𝒲₂`.  It lies in
the set `𝔘` of the inner part, whose domains are finer next to the surface `∂𝒲₂` than those of the
old sequence.  This file proves that the gauge field `𝖢₂`, which is `U₂` on the bonds of `𝒲₂` and
`1` on the others, lies in the set `𝔘(C a)` of the *old* sequence on `W⁺`, if in every component the
data `D_h` of `def:box-fluctuation`(v) are regular with `a`.

## Main definitions

* `Label.chainInnerSites`: the support `𝒲₂ ∩ W⁺`.
* `Label.AreSmallOld.chainInnerMinimiser`: the configuration `U₂`.
* `Label.AreSmallOld.chainInnerField`: the gauge field `𝖢₂`.
* `Label.AreSmallOld.IsInnerRegular`: the three conclusions of `lem:inner-regular`.
* `MinimiserConstants.IsInnerConstant`: they hold with `C a` for data regular with `a ≤ a₂`, at a
  block size `M_c`.

## Main statements

* `Label.AreSmallOld.isInnerRegular`: `lem:inner-regular`, at given numbers.
* `MinimiserConstants.exists_forall_eventually_isInnerConstant`: the numbers exist, and the
  conditions of `eq:layer-condition` hold for every large `M_c`.

## Implementation notes

* The Core states the conditions `eq:plaquette-regular` at the plaquettes with a corner in `𝒲₂` and
  the bonds with an end in `𝒲₂`, with the convention that a set `𝔘_Y` is read on `Y ∩ W⁺`.  At the
  others `𝖢₂` is trivial, so the bounds are stated on `W⁺`, in the form `𝔘_{W⁺}(C a)`;
  `restrict_mem_regularFields_of_subset` gives them on every subset.
* A bond counts for the bound `C a a_j⁻³` if both its ends lie in `Ω''_j`, as in
  `def:regular-fields`; for a bond with its ends in two layers this is the unit of the finer one.
* `Label.AreSmallOld.chainInnerMember` is the restriction of `U_{1,2}` to `𝒲₂`, for fields of the
  whole lattice.  Here `U₂` is formed with the fields of the term on the bonds at `𝒲₁` alone.
* The number is `C a = B₃ max{1, 40 L⁸ C_c C_s} a` (`MinimiserConstants.cutFactor`), that of (H3) of
  `prop:chain-regular`, with `a = a_⋆`; the Core's `α₀ = 4 C_h C_s B₃ a_⋆`, `C_h = 20 L¹⁰ C_c`, is
  larger for the same `C_s`.  Here `exists_surfaceNumbers` supplies `C_s` existentially, so this
  comparison assumes a common choice of the trivial-data bound.
* The surface step and the comparison of the two sequences are those of (H3)
  (`exists_eq_spacingMove_one_of_data_eq_one`,
  `Label.AreSmallOld.restrict_mem_regularFields_of_chainCutSeq`), here with the complement of `𝒲₁`
  in the place of `𝒲₃ \ 𝒲₁`.

## References

* Core: `lem:inner-regular`, `prop:chain-regular`, `lem:chain-sequences`, `def:chain-fields`,
  `def:regular-fields`, `def:box-fluctuation`(v), the convention after
  `def:successive-sequences`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

omit [NeZero N] in
/-- **A field is trivial on the bonds of the layer `0` where its data are** (Core,
`def:regular-fields`(ii)). -/
theorem extend_apply_eq_one_of_data_eq_one {S : Scales} {e R : ℕ}
    {he : e ≤ S.mT} {D : DomainSeq S e he R} {r : ℝ} {hr : G.IsLogRadius r}
    {W Y : Finset (Site S.size)} {V : Data G S} {U : SupportField G W}
    (hU : U ∈ fieldsWithData hr D W V) (hV : V.EqOnLayers D Y 1) {b : Fin 4 × Site S.size}
    (hb : b ∈ bondsIn W) (hbY : b ∈ bondsIn Y) (h₁ : b.2 ∉ D.Ω 1) (h₂ : b.2 + unit _ b.1 ∉ D.Ω 1)
    (B : GField G S.size) : U.extend B b.1 b.2 = 1 := by
  rw [(SupportField.extend_of_mem B U hb).trans (SupportField.extend_of_mem V.background U hb).symm,
    extend_background_apply_of_notMem_Ω_one hU h₁ h₂, hV.background_apply_eq hbY ⟨h₁, h₂⟩,
    Data.background_one]
  rfl

/-- **The support `𝒲₂ ∩ W⁺` of the configuration `U₂`** (Core, `lem:inner-regular`, with the
convention after `def:successive-sequences`). -/
def Label.chainInnerSites {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) : Finset (Site C.size) :=
  ℓ.chainNbhd P 𝒳 2 ∩ ℓ.supportPlus

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)

section Defs

variable (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (F : Data G C.toScales)

/-- **The configuration `U₂` of the fields of the term** (Core, `lem:inner-regular`,
`def:chain-fields`): the minimal configuration of the inner part of the cut sequence, on the support
`𝒲₂ ∩ W⁺`, for the data equal to the fields `F` of the term on the bonds with an end in `𝒲₁` and to
`1` on the others, in the axial gauge of the rule of `𝔟`, in its measurable form. -/
def chainInnerMinimiser : SupportField G (ℓ.chainInnerSites P 𝒳) :=
  measurableAxialMinimiser 𝔟.hr (h𝒳.chainInnerSeq hL 𝔟.M₁ 𝔟.eMc_le_eM) (ℓ.chainInnerSites P 𝒳) 𝔟.hG
    𝔟.𝔱 𝔟.a₀v 𝔟.a₁v (ℓ.chainInnerData P 𝒳 F)

/-- **The gauge field `𝖢₂` of `T^{(0)}`** (Core, `lem:inner-regular`): `U₂` on the bonds of `𝒲₂`,
and `1` on the other bonds.  On the bonds of `𝒲₂` which are not bonds of `W⁺` the configuration `U₂`
is its prescribed data of layer zero (the convention after `def:successive-sequences`); outside `𝒲₂`
these data are `1`. -/
def chainInnerField : GField G C.size :=
  (h𝒳.chainInnerMinimiser 𝔟 hL F).extend (ℓ.chainInnerData P 𝒳 F).background

/-- **The conclusions of `lem:inner-regular`** (Core) for the fields `F` of the term, with a
constant `α`. -/
structure IsInnerRegular (α : ℝ) : Prop where
  /-- `U₂` is defined: it is minimal for its data. -/
  isMinimal : IsMinimal 𝔟.hr (h𝒳.chainInnerSeq hL 𝔟.M₁ 𝔟.eMc_le_eM) (ℓ.chainInnerSites P 𝒳)
    𝔟.hG 𝔟.a₀v (ℓ.chainInnerData P 𝒳 F) (h𝒳.chainInnerMinimiser 𝔟 hL F)
  /-- `𝖢₂ = 1` on the bonds whose ends lie within `M_c a₁ ≥ M₁ a₀` of the complement of `𝒲₂`. -/
  eq_one : ∀ b : Fin 4 × Site C.size,
    (∃ z ∉ ℓ.chainNbhd P 𝒳 2, dinf b.2 z ≤ C.L ^ (𝔟.eMc + 1)) →
    (∃ z ∉ ℓ.chainNbhd P 𝒳 2, dinf (b.2 + unit _ b.1) z ≤ C.L ^ (𝔟.eMc + 1)) →
      h𝒳.chainInnerField 𝔟 hL F b.1 b.2 = 1
  /-- `𝖢₂` satisfies `eq:plaquette-regular` of the old sequence with `α`, on `W⁺`. -/
  mem_regularFields : SupportField.restrict ℓ.supportPlus (h𝒳.chainInnerField 𝔟 hL F) ∈
    regularFields (h𝒳.chainOldSeq hL) ℓ.supportPlus 𝔟.hG α

end Defs

variable {𝔟 : BoundaryParams C G} (hL : 28 ≤ C.L) {K : MinimiserConstants G 𝔟.r C.L}
  {Q : ComparisonConstants} {Cs a₁ a : ℝ} {F : Data G C.toScales}

omit [CompactSpace G.carrier] [NeZero N] in
include h𝒳 in
/-- The points within `M_c a₁` of the complement of `𝒲₂` lie outside `𝒲₁`. -/
theorem notMem_chainNbhd_one_of_dinf_le {x z : Site C.size} (hz : z ∉ ℓ.chainNbhd P 𝒳 2)
    (hxz : dinf x z ≤ C.L ^ (𝔟.eMc + 1)) : x ∉ ℓ.chainNbhd P 𝒳 1 := fun hx ↦ by
  have h₁ := h𝒳.chainWidth_lt_dinf hx hz
  have h₂ := pow_three_mul_le_chainWidth (n := n) (P := P) 𝔟.eMc_add_two_le
  have h₃ : C.L ^ (𝔟.eMc + 1) ≤ C.L ^ 3 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right C.L_pos (by omega)
  omega

omit [NeZero N] in
/-- Outside `𝒲₂` the gauge field `𝖢₂` is `1`: there its data of layer zero are `1`. -/
theorem chainInnerField_of_notMem {b : Fin 4 × Site C.size} (hb : b ∉ bondsIn (ℓ.chainNbhd P 𝒳 2)) :
    h𝒳.chainInnerField 𝔟 hL F b.1 b.2 = 1 := by
  refine (SupportField.extend_of_notMem _ _ fun h ↦ hb (bondsIn_mono inter_subset_left h)).trans ?_
  rw [Data.background_apply]
  refine chainInnerData_of_notMem (Nat.zero_le _) fun h ↦ ?_
  have hd : dinf (b.2 + unit _ b.1) b.2 ≤ C.L ^ (𝔟.eMc + 1) :=
    (dinf_add_unit b.2 b.1).trans (Nat.one_le_pow _ _ C.L_pos)
  have h1 : b.2 ∉ ℓ.chainNbhd P 𝒳 2 ∨ b.2 + unit _ b.1 ∉ ℓ.chainNbhd P 𝒳 2 := by
    by_contra! h
    exact hb (mem_bondsIn.2 h)
  have h0 : dinf b.2 b.2 ≤ C.L ^ (𝔟.eMc + 1) := (dinf_self _).trans_le (Nat.zero_le _)
  have h0' : dinf (b.2 + unit _ b.1) (b.2 + unit _ b.1) ≤ C.L ^ (𝔟.eMc + 1) :=
    (dinf_self _).trans_le (Nat.zero_le _)
  rcases Scales.mem_bondsMeeting.1 h with h | h
  · replace h := Eq.subst (motive := (· ∈ ℓ.chainNbhd P 𝒳 1)) (C.centre_cells_zero_cast b.2) h
    rcases h1 with h1 | h1
    · exact h𝒳.notMem_chainNbhd_one_of_dinf_le h1 h0 h
    · exact h𝒳.notMem_chainNbhd_one_of_dinf_le h1 (by rwa [dinf_comm]) h
  · replace h := Eq.subst (motive := (· ∈ ℓ.chainNbhd P 𝒳 1))
      (C.centre_cells_zero_cast_add_unit b.2 b.1) h
    rcases h1 with h1 | h1
    · exact h𝒳.notMem_chainNbhd_one_of_dinf_le h1 hd h
    · exact h𝒳.notMem_chainNbhd_one_of_dinf_le h1 h0' h

omit [CompactSpace G.carrier] [NeZero N] in
include h𝒳 in
/-- **The collar of `∂𝒲₂` in a component lies in `W⁺`** (Core, the convention after
`def:successive-sequences`): `X ∖ W⁺ ⊆ W_h`, and the collar has no site of `W_h^{∼1}`. -/
theorem chainCollar_inter_unionSites_subset_componentSupport {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ 𝒳) :
    ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.componentSupport X := fun _ hx ↦
  (h𝒳 X hX).mem_componentSupport_of_notMem_oldNbhd (k := 1) (mem_inter.1 hx).2 fun h ↦
    (mem_chainCollar.1 (mem_inter.1 hx).1).2 (mem_chainNbhd.2 ⟨X, hX, h⟩)

omit [CompactSpace G.carrier] [NeZero N] in
include h𝒳 in
/-- **The part of `𝒲₂` off `𝒲₁` lies in `W⁺`** (Core, the convention after
`def:successive-sequences`): `X ∖ W⁺ ⊆ W_h` in every component `X`. -/
theorem compl_chainNbhd_one_inter_chainInnerSites :
    (ℓ.chainNbhd P 𝒳 1)ᶜ ∩ ℓ.chainInnerSites P 𝒳 =
      (ℓ.chainNbhd P 𝒳 1)ᶜ ∩ ℓ.chainNbhd P 𝒳 2 := by
  refine (inter_subset_inter subset_rfl inter_subset_left).antisymm fun x hx ↦ ?_
  obtain ⟨hx₁, hx₂⟩ := mem_inter.1 hx
  obtain ⟨X, hX, hxX⟩ := mem_chainNbhd.1 hx₂
  have hXs := h𝒳 X hX
  exact mem_inter.2 ⟨hx₁, mem_inter.2 ⟨hx₂, ℓ.componentSupport_subset_supportPlus X
    (hXs.mem_componentSupport_of_notMem_oldNbhd (k := 1)
      (hXs.oldNbhd_subset_unionSites le_rfl hXs.oldOrder_lt (by norm_num) hxX)
      fun h ↦ mem_compl.1 hx₁ (mem_chainNbhd.2 ⟨X, hX, h⟩))⟩⟩

/-- The support `𝒲₂ ∩ W⁺` of the inner part, at the numbers of `thm:minimiser`. -/
theorem exists_support_chainInnerSeq (h : 𝔟.IsOfMinimiser K) :
    ∃ W : (h𝒳.chainInnerSeq hL 𝔟.M₁ 𝔟.eMc_le_eM).Support K.eM₁ h.eM₁_le K.R₂,
      W.sites = ℓ.chainInnerSites P 𝒳 := by
  have hc := 𝔟.eMc_add_two_le
  obtain ⟨W, hW⟩ := h.exists_support_toDomainSeq_eq_supportPlus ℓ
  have hΩ : (h𝒳.chainInnerSeq hL 𝔟.M₁ 𝔟.eMc_le_eM).Ω 1 ⊆ ℓ.toDomainSeq.Ω 1 := by
    rw [h𝒳.chainInnerSeq_Ω hL 𝔟.eMc_le_eM le_rfl]
    exact inter_subset_left.trans (h𝒳.chainCutSeq_Ω_one_subset hL 𝔟.M₁_le hc)
  exact ⟨(h𝒳.chainInnerSupport hL (by omega) (h.M₁_eq.symm ▸ K.M₁_pos) h.eM₁_le_eM
    h.R₂_mul_M₁_le).inter (W.ofΩOneSubset hΩ), congrArg (ℓ.chainNbhd P 𝒳 2 ∩ ·) hW⟩

/-- **The hypotheses of `thm:minimiser` hold for the inner part of the cut sequence on `𝒲₂ ∩ W⁺`**
(Core, the proof of `lem:inner-regular`, "The data"). -/
theorem _root_.CoreLean.WilsonLoop.BoundaryParams.IsOfMinimiser.minimiserHyp_chainInnerSeq
    (h : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) :
    (h𝒳.chainInnerSeq hL 𝔟.M₁ 𝔟.eMc_le_eM).MinimiserHyp 𝔟.hr (ℓ.chainInnerSites P 𝒳) 𝔟.hG 𝔟.a₀v
      𝔟.a₁v K.B₃ := by
  obtain ⟨W, hW⟩ := h𝒳.exists_support_chainInnerSeq hL h
  rw [← hW]
  exact h.minimiserHyp hK le_rfl _ W

omit [CompactSpace G.carrier] [NeZero N] in
include h𝒳 in
/-- A point within `M_c a₁` of the complement of `𝒲₂` is not in the first domain of the inner
part (Core, `lem:chain-sequences`(ii)). -/
theorem notMem_chainInnerSeq_Ω_one (hM₁ : 0 < 𝔟.M₁) {x z : Site C.size}
    (hz : z ∉ ℓ.chainNbhd P 𝒳 2) (hxz : dinf x z ≤ C.L ^ (𝔟.eMc + 1)) :
    x ∉ (h𝒳.chainInnerSeq hL 𝔟.M₁ 𝔟.eMc_le_eM).Ω 1 := fun hx ↦ by
  rw [h𝒳.chainInnerSeq_Ω hL 𝔟.eMc_le_eM le_rfl, mem_inter] at hx
  exact h𝒳.notMem_chainCutΩ_one_of_dinf_le hM₁ (by have := 𝔟.eMc_add_two_le; omega)
    (iff_of_true hx.2 hz) hxz hx.1

omit [NeZero N] in
/-- **`𝖢₂ = 1` next to the surface** (Core, `lem:inner-regular`): the bonds of `𝒲₂` whose ends lie
within `M_c a₁` of `∂𝒲₂` are bonds of the layer `0` of the inner part, with the datum `1`. -/
theorem chainInnerField_eq_one (hM₁ : 0 < 𝔟.M₁)
    (hU : IsMinimal 𝔟.hr (h𝒳.chainInnerSeq hL 𝔟.M₁ 𝔟.eMc_le_eM) (ℓ.chainInnerSites P 𝒳) 𝔟.hG
      𝔟.a₀v (ℓ.chainInnerData P 𝒳 F) (h𝒳.chainInnerMinimiser 𝔟 hL F)) {b : Fin 4 × Site C.size}
    (h₁ : ∃ z ∉ ℓ.chainNbhd P 𝒳 2, dinf b.2 z ≤ C.L ^ (𝔟.eMc + 1))
    (h₂ : ∃ z ∉ ℓ.chainNbhd P 𝒳 2, dinf (b.2 + unit _ b.1) z ≤ C.L ^ (𝔟.eMc + 1)) :
    h𝒳.chainInnerField 𝔟 hL F b.1 b.2 = 1 := by
  obtain ⟨z₁, hz₁, hd₁⟩ := h₁
  obtain ⟨z₂, hz₂, hd₂⟩ := h₂
  have hΩ₁ := h𝒳.notMem_chainInnerSeq_Ω_one hL hM₁ hz₁ hd₁
  have hΩ₂ := h𝒳.notMem_chainInnerSeq_Ω_one hL hM₁ hz₂ hd₂
  have hdata : (ℓ.chainInnerData P 𝒳 F).EqOnLayers (h𝒳.chainInnerSeq hL 𝔟.M₁ 𝔟.eMc_le_eM)
      (ℓ.chainNbhd P 𝒳 1)ᶜ 1 := ⟨fun j hj b _ hb₁ hb₂ ↦ chainInnerData_of_notMem hj fun h ↦
    (Scales.mem_bondsMeeting.1 h).elim (mem_compl.1 hb₁) (mem_compl.1 hb₂)⟩
  rw [chainInnerField, extend_background_apply_of_notMem_Ω_one hU.1.2 hΩ₁ hΩ₂,
    hdata.background_apply_eq (mem_bondsIn.2
      ⟨mem_compl.2 (h𝒳.notMem_chainNbhd_one_of_dinf_le hz₁ hd₁),
        mem_compl.2 (h𝒳.notMem_chainNbhd_one_of_dinf_le hz₂ hd₂)⟩) ⟨hΩ₁, hΩ₂⟩,
    Data.background_one]
  rfl

omit [NeZero N] in
/-- **The two cases at a site**: its neighbours lie in `𝒲₂`, or `𝖢₂` is trivial on the bonds between
them. -/
theorem siteNbhd_subset_or_chainInnerField_eqOnBondsIn_one (hM₁ : 0 < 𝔟.M₁)
    (hU : IsMinimal 𝔟.hr (h𝒳.chainInnerSeq hL 𝔟.M₁ 𝔟.eMc_le_eM) (ℓ.chainInnerSites P 𝒳) 𝔟.hG
      𝔟.a₀v (ℓ.chainInnerData P 𝒳 F) (h𝒳.chainInnerMinimiser 𝔟 hL F)) (x : Site C.size) :
    siteNbhd {x} 1 ⊆ ℓ.chainNbhd P 𝒳 2 ∨
      EqOnBondsIn (siteNbhd {x} 1) (h𝒳.chainInnerField 𝔟 hL F).toConfig
        (1 : GField G C.size).toConfig := by
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  obtain ⟨z, hz, hzW⟩ := not_subset.1 h
  have key : ∀ y ∈ siteNbhd {x} 1, dinf y z ≤ C.L ^ (𝔟.eMc + 1) := fun y hy ↦ by
    obtain ⟨x₁, hx₁, hy⟩ := mem_siteNbhd.1 hy
    obtain ⟨x₂, hx₂, hz⟩ := mem_siteNbhd.1 hz
    rw [mem_singleton.1 hx₁] at hy
    rw [mem_singleton.1 hx₂, dinf_comm] at hz
    have h₁ := dinf_triangle y x z
    have h₂ : C.L ^ 1 ≤ C.L ^ (𝔟.eMc + 1) := Nat.pow_le_pow_right C.L_pos (by omega)
    rw [pow_one] at h₂
    omega
  refine eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  exact h𝒳.chainInnerField_eq_one hL hM₁ hU ⟨z, hzW, key _ hb₁⟩ ⟨z, hzW, key _ hb₂⟩

/-- **The inner configuration next to the surface** (Core, the proof of `lem:inner-regular`, "Next
to the surface"): `U₂ = (e^{ia₀H})^w` on the bonds in `𝒲₂ \ 𝒲₁`, with
`a_h‖H(x)‖ + a_h²‖(∇H)(x)‖ + a_h³‖(D^*DH)(x)‖ + a_h³‖(ΔH)(x)‖ ≤ L⁸ C_c · 4 C_s B₃ a` at the sites
`x` within half the width `M R_{h+1} a_{h+1}` of the complement of `𝒲₂`. -/
theorem exists_chainInnerMinimiser_eq_spacingMove_one (h : 𝔟.IsOfMinimiser K)
    (hT : K.HasTrivialDataBound 𝔟.hr 𝔟.hG Q Cs a₁) (hQ : Q.LayerCondition C.L 𝔟.eMc)
    (ha₀ : 0 ≤ a) (ha : a ≤ a₁)
    (hV : IsRegularData 𝔟.hr (h𝒳.chainInnerSeq hL 𝔟.M₁ 𝔟.eMc_le_eM) (ℓ.chainInnerSites P 𝒳)
      (ℓ.chainInnerData P 𝒳 F) a)
    (hU : IsMinimal 𝔟.hr (h𝒳.chainInnerSeq hL 𝔟.M₁ 𝔟.eMc_le_eM) (ℓ.chainInnerSites P 𝒳) 𝔟.hG
      𝔟.a₀v (ℓ.chainInnerData P 𝒳 F) (h𝒳.chainInnerMinimiser 𝔟 hL F)) :
    ∃ (H : Form1 N C.size) (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site C.size → G.carrier),
      EqOnBondsIn ((ℓ.chainNbhd P 𝒳 1)ᶜ ∩ ℓ.chainNbhd P 𝒳 2)
        (h𝒳.chainInnerField 𝔟 hL F).toConfig
        ((1 : GField G C.size).spacingMove hH w).toConfig ∧
      ∀ x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2)ᶜ (chainWidth C n P / 2),
        comparisonFieldSize (1 : GField G C.size) H (C.spacing (P.oldOrder n)) x ≤
          (C.L : ℝ) ^ 8 * Q.Cc C.L * (4 * Cs * K.B₃ * a) := by
  have hc := 𝔟.eMc_add_two_le
  have hmT := C.eM_le_mT
  have hfar : ∀ {d x z}, x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2)ᶜ d → z ∉ (ℓ.chainNbhd P 𝒳 1)ᶜ →
      chainWidth C n P < dinf x z + d := fun {d x z} hx hz ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
    have h₁ := h𝒳.chainWidth_lt_dinf (not_not.1 (mt mem_compl.2 hz)) (mem_compl.1 hy)
    have h₂ := dinf_triangle z x y
    rw [dinf_comm z x] at h₂
    omega
  have hhalf := minimalDepthBound_add_le_half_chainWidth (n := n) (P := P) hL hc
  -- a point of `𝒲₁ᶜ` beyond `ρ_h` of the complement of `𝒲₂` lies in the layer `h`
  have hΩ : ∀ x ∈ (ℓ.chainNbhd P 𝒳 1)ᶜ,
      x ∉ siteNbhd (ℓ.chainNbhd P 𝒳 2)ᶜ (C.minimalDepthBound 𝔟.eMc (P.oldOrder n)) →
        x ∈ (h𝒳.chainInnerSeq hL 𝔟.M₁ 𝔟.eMc_le_eM).Ω (P.oldOrder n) := fun x hx hxB ↦ by
    have hx₂ : x ∈ ℓ.chainNbhd P 𝒳 2 := by
      by_contra hx₂
      exact hxB (mem_siteNbhd.2 ⟨x, mem_compl.2 hx₂, (dinf_self x).trans_le (Nat.zero_le _)⟩)
    obtain ⟨X, hX, -⟩ := mem_chainNbhd.1 hx₂
    rw [h𝒳.chainInnerSeq_Ω hL 𝔟.eMc_le_eM (h𝒳 X hX).isActive.one_le_oldOrder]
    exact mem_inter.2 ⟨mem_chainCutΩ_of_notMem_chainStrip 𝔟.M₁_le (by omega)
      (h𝒳.chainCollar_subset_chainOldΩ (mem_chainCollar.2
        ⟨chainNbhd_mono (by norm_num) hx₂, mem_compl.1 hx⟩)) le_rfl
      fun hs ↦ hxB (mem_inter.1 hs).2, hx₂⟩
  have hdata : ∀ j (hj : j ≤ C.k), ∀ b ∈ (h𝒳.chainInnerSeq hL 𝔟.M₁ 𝔟.eMc_le_eM).layerBonds j hj,
      b ∈ C.bondsWithin j hj ((ℓ.chainNbhd P 𝒳 1)ᶜ ∩ ℓ.chainInnerSites P 𝒳) →
        ℓ.chainInnerData P 𝒳 F j b.1 b.2 = 1 := fun j hj b _ hbY ↦
    chainInnerData_of_notMem hj fun hb ↦ by
      obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbY
      exact (Scales.mem_bondsMeeting.1 hb).elim (mem_compl.1 (mem_inter.1 h₁).1)
        (mem_compl.1 (mem_inter.1 h₂).1)
  obtain ⟨H, hH, w, heq, -, -, hsize⟩ := exists_eq_spacingMove_one_of_data_eq_one (P := P)
    (Y := (ℓ.chainNbhd P 𝒳 1)ᶜ) (B := siteNbhd (ℓ.chainNbhd P 𝒳 2)ᶜ) h hL ℓ.ord_le hT hQ ha₀ ha
    (h𝒳.exists_support_chainInnerSeq hL h) hV (h.a₀v_eq ▸ hU)
    (fun _ he' he ↦ (h𝒳.isUnion_chainNbhd_of_le he he' 1).compl)
    (by rw [chainInnerSeq, DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self _)]
        exact disjoint_empty_right _)
    (fun {d r x y} hx hxy ↦ by
      obtain ⟨z, hz, hxz⟩ := mem_siteNbhd.1 hx
      exact mem_siteNbhd.2 ⟨z, hz, (dinf_triangle y x z).trans (add_le_add hxy hxz)⟩)
    hfar hΩ hdata
  refine ⟨H, hH, w, ?_, hsize⟩
  rw [← h𝒳.compl_chainNbhd_one_inter_chainInnerSites]
  intro b hb
  have hbS := bondsIn_mono inter_subset_right hb
  exact (congrArg Subtype.val ((SupportField.extend_of_mem _ _ hbS).trans
    (SupportField.extend_of_mem 1 _ hbS).symm)).trans
      (congrArg Subtype.val (congrFun heq ⟨b, hb⟩))

/-- **The inner configuration in the units of the old sequence** (Core, `lem:inner-regular`), at
given numbers, for data regular on the inner part with a constant `0 ≤ a ≤ a₁` and `1536 N θ ≤ 1`,
`θ = L⁸ C_c · 4 C_s B₃ a`: the constant is `C a`, `C = B₃ max{1, 40 L⁸ C_c C_s}` (`cutFactor`). -/
theorem isInnerRegular (h : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (hT : K.HasTrivialDataBound 𝔟.hr 𝔟.hG Q Cs a₁) (ha₁ : a₁ ≤ K.a₁v)
    (hQ : Q.LayerCondition C.L 𝔟.eMc) (ha₀ : 0 ≤ a) (ha : a ≤ a₁)
    (hθ : 1536 * N * ((C.L : ℝ) ^ 8 * Q.Cc C.L * (4 * Cs * K.B₃ * a)) ≤ 1)
    (hV : IsRegularData 𝔟.hr (h𝒳.chainInnerSeq hL 𝔟.M₁ 𝔟.eMc_le_eM) (ℓ.chainInnerSites P 𝒳)
      (ℓ.chainInnerData P 𝒳 F) a) :
    h𝒳.IsInnerRegular 𝔟 hL F (K.cutFactor Q Cs * a) := by
  have hUn := (h.minimiserHyp_chainInnerSeq h𝒳 hL hK).toMinimiserUniquenessHyp
  have haa : a ≤ 𝔟.a₁v := h.a₁v_eq.symm ▸ ha.trans ha₁
  have hU := hUn.isMinimal_measurableAxialMinimiser 𝔟.𝔱 (hV.mono haa)
  have hM₁ : 0 < 𝔟.M₁ := h.M₁_eq.symm ▸ K.M₁_pos
  have hα := (mul_nonneg K.B₃_nonneg ha₀).trans (K.B₃_mul_le_cutFactor_mul Q Cs ha₀)
  obtain ⟨H, hH, w, heq, hsize⟩ :=
    h𝒳.exists_chainInnerMinimiser_eq_spacingMove_one hL h hT hQ ha₀ ha hV hU
  refine ⟨hU, fun b h₁ h₂ ↦ h𝒳.chainInnerField_eq_one hL hM₁ hU h₁ h₂,
    h𝒳.restrict_mem_regularFields_of_chainCutSeq hL (𝔟 := 𝔟)
      (D := h𝒳.chainInnerSeq hL 𝔟.M₁ 𝔟.eMc_le_eM) (S := ℓ.chainInnerSites P 𝒳) hα ?_ (fun _ ↦ id)
      (fun {j x} _ hx _ hxj ↦ ?_)
      (fun x _ ↦ (h𝒳.siteNbhd_subset_or_chainInnerField_eqOnBondsIn_one hL hM₁ hU x).imp
        (fun h ↦ inter_subset_inter h subset_rfl) fun h ↦ h.mono inter_subset_left) hθ
      (K.ten_mul_le_cutFactor_mul Q Cs ha₀) ⟨H, hH, w, heq.mono fun z hz ↦ mem_inter.2
        ⟨mem_compl.2 (mem_chainCollar.1 (h𝒳.chainStrip_subset_chainCollar (Nat.div_le_self _ _)
          (mem_inter.1 hz).2)).2, (mem_inter.1 (mem_inter.1 hz).1).1⟩,
        fun z hz ↦ hsize z (mem_inter.1 (mem_inter.1 hz).2).2⟩⟩
  · rw [chainInnerField, SupportField.restrict_extend, chainInnerMinimiser,
      hUn.measurableAxialMinimiser_eq]
    exact regularFields_mono (K.B₃_mul_le_cutFactor_mul Q Cs ha₀)
      (hUn.axialMinimiser_mem_regularFields _ ha₀ haa hV)
  · rcases j.eq_zero_or_pos with rfl | hj
    · simp [DomainSeq.Ω_zero]
    · rw [h𝒳.chainInnerSeq_Ω hL 𝔟.eMc_le_eM hj]
      exact mem_inter.2 ⟨hxj, (mem_inter.1 hx).1⟩

end Label.AreSmallOld

/-! ### The numbers of a run -/

open Label

namespace MinimiserConstants

variable {r : ℝ} {L : ℕ}

/-- **`lem:inner-regular` for data `D_h` regular with `a ≤ a₂`, at the block size `M_c = L^{eMc}`**
(Core), for the numbers `K` of `thm:minimiser`: for every system of scales with the scale factor
`L`, all numbers `𝔫` of the stages formed with `K` and `M_c`, every label, all small and old
components `𝒳`, and all fields `F` of the term such that in every component the data `D_h` of
`def:box-fluctuation`(v) are regular with a constant `0 ≤ a ≤ a₂`, the three conclusions of
`lem:inner-regular` hold with the constant `C a`. -/
def IsInnerConstant (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (Cu a₂ : ℝ) (eMc : ℕ) : Prop :=
  ∀ ⦃C : CubeSystem⦄ (𝔫 : StageNumbers C G), 𝔫.UsesMinimiserConstants K hr hG eMc →
    ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄
      ⦃𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
      (hL : 28 ≤ C.L) ⦃F : Data G C.toScales⦄ ⦃a : ℝ⦄, 0 ≤ a → a ≤ a₂ →
      (∀ X ∈ 𝒳, IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.boxHalfSites P X)
        (ℓ.boxHalfData P X F) a) →
      h𝒳.IsInnerRegular 𝔫.toBoundaryParams hL F (Cu * a)

variable {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **`lem:inner-regular` at given numbers of `prop:comparison`** (Core): where `thm:minimiser`
holds at `K` and `prop:comparison` at `Q`, there are `C_s ≥ 1` and `0 < a₂ ≤ a^v_1` with the
conclusions of the lemma for data `D_h` regular with `a ≤ a₂`, at every large block size `M_c`
(`exists_surfaceNumbers`). -/
theorem IsMinimalOrbit.exists_eventually_isInnerConstant (hK : K.IsMinimalOrbit hr hG)
    {Q : ComparisonConstants} (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ a₂ : ℝ, 0 < a₂ ∧ a₂ ≤ K.a₁v ∧
      ∀ᶠ eMc in Filter.atTop, K.IsInnerConstant hr hG (K.cutFactor Q Cs) a₂ eMc := by
  obtain ⟨Cs, hCs, a₂, ha₂, ha₂v, hT, hθ, hev⟩ := hK.exists_surfaceNumbers hQ
  refine ⟨Cs, hCs, a₂, ha₂, ha₂v, hev.mono ?_⟩
  rintro eMc ⟨hMc, hRM⟩ C 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 hL F a ha₀ ha hF
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have hF' := h𝒳.isRegularData_chainInnerData_on (Y := ℓ.supportPlus) (𝔟 := 𝔫.toBoundaryParams)
    hL rfl ha₀ hF (W := ℓ.chainInnerSites P.toOperationParams 𝒳) inter_subset_right
  exact h𝒳.isInnerRegular hL (K := K) ⟨h𝔫.cubeTest_eq, hRM⟩ hK hT ha₂v hMc ha₀ ha
    (hθ a ha₀ ha) hF'

/-- **The numbers of `lem:inner-regular` exist** (Core, `sec:constants`), for a connected `G`:
numbers `Q` of `prop:comparison`, which depend on `L` and `G` only; for all numbers `K` at which
`thm:minimiser` holds, `C_s ≥ 1` and `0 < a₂ ≤ a^v_1`; and then every large block size `M_c`. -/
theorem exists_forall_eventually_isInnerConstant [ConnectedSpace G.carrier] (L : ℕ)
    (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Q : ComparisonConstants, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
      ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ a₂ : ℝ, 0 < a₂ ∧ a₂ ≤ K.a₁v ∧
        ∀ᶠ eMc in Filter.atTop, K.IsInnerConstant hr hG (K.cutFactor Q Cs) a₂ eMc :=
  (exists_comparesAt_minimiserConstants L hr hG).imp fun _ hQ K hK ↦
    hK.exists_eventually_isInnerConstant (hQ K)

end MinimiserConstants

end WilsonLoop

end CoreLean
