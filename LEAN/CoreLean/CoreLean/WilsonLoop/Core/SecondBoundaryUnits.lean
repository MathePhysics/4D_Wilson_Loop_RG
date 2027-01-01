module

public import CoreLean.WilsonLoop.Core.BoundaryFieldSecond
public import CoreLean.WilsonLoop.Core.ChainSecondSetting
public import CoreLean.WilsonLoop.Core.FirstFieldBounds

/-!
# The units near the boundary of the domain of the second link

Near the boundary of `Y₂` there is no box of a component, and the layers of the outer part of the cut
sequence, of the old, and of the new sequence are the same (Core, `lem:boundary-field-second`, "The
distance").  So the decay of the second field near this boundary, which is proved in the units of its
own sequence, is a bound in the units of the setting of the second link.

## Main statements

* `Label.AreSmallOld.sc_chainOldSeq_eq_chainNewSeq`: the old and the new layers near the boundary.
* `Label.AreSmallOld.mem_secondSetting_X_of_dinf_le`: the sites near the domain of the second link lie
  in the set on which its fields are given.
* `Label.AreSmallOld.unit_secondSetting_le`: the decay in the units of the second link.

## References

* Core `lem:boundary-field-second`, `lem:second-sequence`, `eq:unit-norms`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Transports Lattices SeqDom SequenceIndex WalkFamilies WalkLocal Blocks

open scoped Label

/-- **The Hölder number reads the unit of the site and the set of the fields only** (Core,
`eq:unit-norms`): it is the same for two settings with the same set `X` and the same layer of `y`. -/
theorem LocalisedSetting.unitHolder_eq_of_sc_eq {N : ℕ} {S : Scales} {e₁ e₁' R₁ R₁' e₂ e₂' R₂ R₂' : ℕ}
    {he₁ : e₁ ≤ S.mT} {he₁' : e₁' ≤ S.mT} {he₂ : e₂ ≤ S.mT} {he₂' : e₂' ≤ S.mT}
    {𝔖 : LocalisedSetting he₁ R₁ he₁' R₁'} {𝔗 : LocalisedSetting he₂ R₂ he₂' R₂'} (hX : 𝔖.X = 𝔗.X)
    {y : Site S.size} (hy : 𝔖.D.toDomSeq.sc y = 𝔗.D.toDomSeq.sc y) (β : ℝ) (U : Config N S.size)
    (c : Form1 N S.size) : 𝔖.unitHolder β U c y = 𝔗.unitHolder β U c y := by
  have h₁ : 𝔖.D.spacingAt y = 𝔗.D.spacingAt y := congrArg S.spacing hy
  unfold LocalisedSetting.unitHolder
  rw [h₁, hX, hy]

namespace Label.AreSmallOld

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  {hL : 28 ≤ C.L} (𝔟 : BoundaryParams C G) {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}

include h𝒳 in
/-- **Near the boundary of a domain the layers of the old sequence are those of the new one** (Core,
`lem:boundary-field-second`, "The distance"): a site there lies in no box. -/
theorem sc_chainOldSeq_eq_chainNewSeq (hY₂ : Cubes.IsUnionOfComponents 𝒳 Y₂) {y : Site C.size}
    (hy : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂) (7 * (C.L ^ 𝔟.eMc * C.L ^ n)))
    (hy' : y ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂)ᶜ (7 * (C.L ^ 𝔟.eMc * C.L ^ n))) :
    (h𝒳.chainOldSeq hL).toDomSeq.sc y = (h𝒳.chainNewSeq hL).toDomSeq.sc y := by
  have hS := h𝒳.isSourceRegion_outerWalkSeq hL 𝔟 le_rfl
  have hpos : 0 < C.L ^ n := Nat.pow_pos C.L_pos
  have hM : C.L ^ 𝔟.eMc < C.M := by
    have h := C.pow_eMc_le_M hL 𝔟.eMc_add_two_le
    have h₀ : 0 < C.L ^ 𝔟.eMc := Nat.pow_pos C.L_pos
    omega
  have hlt : C.L ^ 𝔟.eMc * C.L ^ n < C.M * C.L ^ n := Nat.mul_lt_mul_of_pos_right hM hpos
  have hbox : ∀ X ∈ 𝒳, y ∉ ℓ.treatedBox P.toOperationParams X := fun X hX h ↦ by
    have h₁ := hS.le_dinf hY₂ hX h hy hy'
    rw [dinf_self] at h₁
    omega
  refine RetainedSmallField.sc_eq_of_iff (h𝒳.chainOldSeq hL).toDomSeq (h𝒳.chainNewSeq hL).toDomSeq rfl y
    fun j ↦ ⟨fun h ↦ ℓ.chainOldΩ_subset_chainNewΩ j h, fun h ↦ ?_⟩
  exact ((h𝒳.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le j).trans
    (chainCutΩ_subset_chainOldΩ j)) (hS.mem_Ω j y h hbox)

/-- **The sites near the domain of the second link lie in the set `X = Y₂^∼ ∩ (W⁺ ∪ 𝒵)` on which its
fields are given** (Core, `sec:chain-estimates`, (G2)): those within the distance `a_m + 1` of a site of
`Y'^+` in the layer `m` of the old sequence. -/
theorem mem_secondSetting_X_of_dinf_le {Y₀ : Finset (Site C.size)} {x w : Site C.size}
    (hx : x ∈ (h𝒳.secondSetting 𝔟 hL Y₀).plusSites)
    (hw : dinf x w ≤ C.L ^ (h𝒳.chainOldSeq hL).toDomSeq.sc x + 1) :
    w ∈ (h𝒳.secondSetting 𝔟 hL Y₀).X := by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
  rw [h𝒳.secondSetting_Y] at hy
  obtain ⟨hy₁, hy₂⟩ := mem_inter.1 hy
  have hsc : (h𝒳.chainOldSeq hL).toDomSeq.sc x ≤ n := (h𝒳.chainOldSeq hL).sc_le_of_notMem (by
    have h : (h𝒳.chainOldSeq hL).Ω (n + 1) = ∅ := chainOldΩ_of_gt n.lt_succ_self
    simp [h])
  have hwy : dinf w y ≤ C.L ^ (h𝒳.chainOldSeq hL).toDomSeq.sc x + 2 := by
    have h₁ := dinf_triangle w x y
    rw [dinf_comm w x] at h₁
    omega
  have hM : 28 ≤ C.M := hL.trans C.L_le_M
  have hp : C.L ^ (h𝒳.chainOldSeq hL).toDomSeq.sc x ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hsc
  have hp₀ : 0 < C.L ^ n := Nat.pow_pos C.L_pos
  refine mem_inter.2 ⟨(siteNbhd_mono subset_rfl ?_).trans
    ((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 Y₀) (mem_siteNbhd.2 ⟨y, (mem_sdiff.1 hy₁).1, hwy⟩), ?_⟩
  · rw [mul_one, CubeSystem.pi_side]
    have h₂ : 28 * C.L ^ n ≤ C.M * C.L ^ n := Nat.mul_le_mul_right _ hM
    omega
  rcases Nat.eq_zero_or_pos ((h𝒳.chainOldSeq hL).toDomSeq.sc x) with h₀ | h₀
  · refine h𝒳.mem_chainNewSupport_of_dinf_le (mem_union_left _ hy₂) ?_
    rw [h₀, pow_zero] at hwy
    have h₂ : C.M * 28 ≤ C.M * C.L := Nat.mul_le_mul_left _ hL
    omega
  · refine mem_union_left _ (ℓ.linkSupport_subset_supportPlus (mem_linkSupport_of_mem_Ω (h𝒳.chainOldSeq hL)
      (by norm_num) h𝒳.chainOldΩ_one.subset (e' := 1) (by have := C.eM₂_add_two_le; omega) h₀
        (hsc.trans ℓ.ord_le) (x := x) ((h𝒳.chainOldSeq hL).toDomSeq.mem_sc x) ?_))
    rw [dinf_comm, pow_one]
    have h₂ : 28 * C.L ^ (h𝒳.chainOldSeq hL).toDomSeq.sc x ≤
      C.L * C.L ^ (h𝒳.chainOldSeq hL).toDomSeq.sc x := Nat.mul_le_mul_right _ hL
    have h₃ : 0 < C.L ^ (h𝒳.chainOldSeq hL).toDomSeq.sc x := Nat.pow_pos C.L_pos
    omega

/-- **The decay of the second field in the units of the second link** (Core,
`lem:boundary-field-second`): a field which decays near the boundary of `Y₂` in the units of the outer
part of the cut sequence has, at the sites next to the domain of the second link and near this boundary,
the bound `B₀ 4^{-(n-m)}` in the units of the old sequence, `m` the layer of the new sequence; the gauge
field is read on the bonds of `X`. -/
theorem unit_secondSetting_le (hY₂ : Cubes.IsUnionOfComponents 𝒳 Y₂) {eW : ℕ} {hw : eW ≤ 𝔟.eMc}
    {e' R' : ℕ} {he' : e' ≤ C.mT} {𝔗 : LocalisedSetting (hw.trans (by
      have := 𝔟.eMc_add_two_le; have := C.eM_le_mT; omega)) (27 * C.L ^ (𝔟.eMc - eW)) he' R'}
    (hD : 𝔗.D = outerWalkSeq[h𝒳, hL, 𝔟, hw])
    (hX : 𝔗.X = (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X) {β B₀ : ℝ}
    {V : GField G C.size} {H : Form1 N C.size}
    (h : 𝔗.DecaysNearBoundary β V.toConfig H ((C.pi n ℓ.ord_le).unionSites Y₂)
      (7 * (C.L ^ 𝔟.eMc * C.L ^ n)) n B₀) {x : Site C.size}
    (hx : x ∈ (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).plusSites)
    (hx' : x ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂)ᶜ (7 * (C.L ^ 𝔟.eMc * C.L ^ n))) :
    unitNorm ((SupportField.restrict (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X
        V).extend 1).toConfig H
        ((h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D.spacingAt x) x +
      (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).unitHolder β
        ((SupportField.restrict (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X
          V).extend 1).toConfig H x ≤
      B₀ * (1 / 4) ^ (n - (h𝒳.chainNewSeq hL).toDomSeq.sc x) := by
  have hpos : 0 < C.L ^ 𝔟.eMc * C.L ^ n := Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos)
  have hxY : x ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂) (7 * (C.L ^ 𝔟.eMc * C.L ^ n)) :=
    siteNbhd_mono (fun w hw' ↦ (mem_sdiff.1 (mem_inter.1 hw').1).1) (by omega) (mem_inter.1 hx).2
  have h₁ : outerWalkSeq[h𝒳, hL, 𝔟, hw].toDomSeq.sc x = (h𝒳.chainOldSeq hL).toDomSeq.sc x :=
    sc_outerWalkSeq hY₂ hxY hx'
  have h₂ : (h𝒳.chainOldSeq hL).toDomSeq.sc x = (h𝒳.chainNewSeq hL).toDomSeq.sc x :=
    h𝒳.sc_chainOldSeq_eq_chainNewSeq 𝔟 hY₂ hxY hx'
  have h₃ : 𝔗.D.toDomSeq.sc x =
      (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D.toDomSeq.sc x := by
    rw [hD]
    exact h₁
  have h₄ : 𝔗.D.spacingAt x =
      (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D.spacingAt x := congrArg C.spacing h₃
  have hU : EqOnBondsIn (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X
      ((SupportField.restrict (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X
        V).extend 1).toConfig V.toConfig :=
    SupportField.eqOnBondsIn_toConfig_extend_restrict _ V 1
  have h₅ := h x hxY hx'
  rw [LocalisedSetting.unitHolder_eq_of_sc_eq hX h₃, h₄, h₃] at h₅
  have h₆ : (h𝒳.secondSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D.toDomSeq.sc x =
      (h𝒳.chainNewSeq hL).toDomSeq.sc x := h₂
  rw [h₆] at h₅
  rw [LocalisedSetting.unitHolder_congr_field hU (fun w hw' ↦ h𝒳.mem_secondSetting_X_of_dinf_le 𝔟 hx hw'),
    unitNorm_congr hU (mem_inter.1 hx).1 (fun μ ↦ h𝒳.mem_secondSetting_X_of_dinf_le 𝔟 hx
      ((dinf_self_add_unit x μ).trans (Nat.le_add_left _ _)))]
  exact h₅

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
