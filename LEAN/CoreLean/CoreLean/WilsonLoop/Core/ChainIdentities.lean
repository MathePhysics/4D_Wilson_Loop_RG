module

public import CoreLean.WilsonLoop.Core.ChainHypotheses
public import CoreLean.WilsonLoop.Core.ChainNewBase
public import CoreLean.WilsonLoop.Core.ChainOuterBase
public import CoreLean.WilsonLoop.Core.ChainSupports
public import CoreLean.WilsonLoop.Core.SupportBackgroundBase

/-!
# The identities of the chain — `prop:chain-identities`(i), (ii)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:chain-identities`) expresses each member
of the chain (`def:chain-members`) through the next, under the hypotheses (H1)–(H3)
(`Label.RChoice.ChainHyp`):

* (i) `U_1 = (e^{ia₀𝓗_𝒴(𝔟_1)}U_{n,Λ})^{w_1}` on the bonds of `𝒴`, where `𝓗_𝒴` is the function `𝓗`
  of `def:background-field` of the outer part of the cut sequence on the support `𝒴`, at the
  restriction of the pair `(U_{n,Λ}, J(U_{n,Λ}))`, and `𝔟_1 = 𝖻(𝖵^c, 𝖵^Λ_𝒴)`;
* (ii) `U_{n,Λ} = (e^{ia₀𝓗_n(𝔟_Λ)}U_n)^{w_2}`, where `𝓗_n` is the function `𝓗` of the new sequence
  at the pair `(U_n, J(U_n))` and `𝔟_Λ = 𝖻(𝖵^Λ, 𝖵^n)`.

This file states (i) and (ii) as the Core does, on the bonds of `𝒴` and of `W⁺ ∪ 𝒵`, with `𝓗`
the background field on a support (`DomainSeq.supportMovedConfig`) at a continuation of the member
which is a base of `thm:background-field` on the support (`DomainSeq.IsSupportBackgroundBase`), on
the polydisc `‖B‖_∞ ≤ C_dε₁` of (H2), and with a gauge transformation trivial off the first domain.
Both follow the Core's proof: the member on the left, restricted to the support, and the moved
configuration transformed by `w_B` are minimal for the same data, hence in one orbit of `𝒢_𝐁`; on
the other bonds both ends lie off the first domain, where the field `𝓗` vanishes, the
transformation is trivial and the members are their data
(`DomainSeq.IsSupportBackgroundBase.exists_toSupported_eq_gauge_of_eq_base`).  Both are proved from
`thm:minimiser` on the supports (`DomainSeq.MinimiserUniquenessHyp`).  The base is provided by
`HasSupportBackgroundField` (`HasSupportBackgroundField.isSupportBackgroundBase`) at every
continuation with the bounds `eq:base-setting` on a set `𝒩` as in `lem:base-setting`: for (i) on the
support `𝒴 ∩ W` of `def:support` (`Label.AreSmallOld.chainOuterInterSupport`), with `𝒩 = W⁺`
(`ChainHyp.isSupportBackgroundBase_chainOuter`), and for (ii) on the support `W ∪ 𝒵`
(`Label.AreSmallOld.chainNewUnionSupport`), with `𝒩 = W⁺ ∪ 𝒵`
(`ChainHyp.isSupportBackgroundBase_chainNew`).  So (i) and (ii) follow from
`HasSupportBackgroundField` (which holds in the regime of `thm:minimiser`,
`eventually_hasSupportBackgroundField`) and the open steps of that file
(`exists_chainOuterMember_eq_of_hasSupportBackgroundField`,
`exists_chainBoxMember_eq_of_hasSupportBackgroundField`).

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.norm_dataRows_chainBoxData_newData_le`,
  `ChainHyp.norm_dataRows_chainCutData_chainOuterAverages_le`: the rows of (ii) and (i) are bounded
  by `C_dε₁` (H2); those of (ii) vanish off the boxes.
* `ChainHyp.norm_toLayer_chainBoxData_newData_sub_one_le`,
  `ChainHyp.norm_toLayer_chainCutData_chainOuterAverages_sub_one_le`: the quotients of the data of
  (ii) and (i) lie in the ball of radius `r_G` about `1` (H2).
* `ChainHyp.chainCutMember_extend_eq_chainBoxMember_extend`: `U_{1,2}` and `U_{n,Λ}` agree on the
  bonds of `𝒴` which are not bonds of `𝒴 ∩ W`.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_chainOuterMember_eq`: (i), on the bonds of
  `𝒴`; `ChainHyp.exists_restrict_chainCutMember_eq_of_restrict_eq`: (i) at every continuation of
  `U_{n,Λ}`, on the bonds of `𝒴 ∩ W⁺`;
  `ChainHyp.exists_chainOuterMember_eq_of_hasSupportBackgroundField`: (i) under
  `HasSupportBackgroundField`.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_chainBoxMember_eq`: (ii), on the bonds of
  `W⁺ ∪ 𝒵`, and `ChainHyp.exists_chainBoxMember_eq_of_hasSupportBackgroundField`: (ii) under
  `HasSupportBackgroundField`.

## Implementation notes

* **The rows.**  The background fields are read at the rows of the two data (`DomainSeq.dataRows`):
  in (ii) at `(1/i) log(𝖵^Λ (𝖵^n)⁻¹)`, which is the Core's `B = -B_Λ` on the bonds with an end in
  `Λ_𝒳` and `0` on the others (where the two data agree), and in (i) at
  `B_1 = (1/i) log(𝖵^c (𝖵^Λ_𝒴)⁻¹)`.
* **The Dirichlet domain of (i).**  The Core forms the operators of the outer part "with the
  Dirichlet domain `𝒴 ∩ W`" (the remark after `def:chain-members`): `𝒴` carries a configuration in
  `W⁺` only, and (H1) asks the regularity of `𝖵^Λ_𝒴` on `𝒴 ∩ W⁺` only
  (`ChainHyp.isRegularData_outer`), the data being irregular in the regions of large fields outside
  the first domain.  On the bonds of `𝒴` which are not bonds of `𝒴 ∩ W`, `U_{1,2}` and `U_{n,Λ}`,
  continued by their data, are both the data `V''` of the layer `0`: such a bond has no end in `𝒵`,
  the part of `𝒵` outside `𝒲₂` lying in `Ω_1 ⊂ W`
  (`AreSmallOld.treatedRegion_inter_chainOuterRegion_subset`).  So (i) holds on all the bonds of
  `𝒴` at `U_{n,Λ}` continued by its data, and on the bonds of `𝒴 ∩ W⁺` at every continuation.
* **The Dirichlet domain of (ii).**  The Core applies `thm:background-field` to the new sequence at
  the base `U_n`, given on `W⁺ ∪ 𝒵`, without a set `𝒩` for that Dirichlet domain; by the convention
  at the end of `thm:support` and `lem:support-moved-minimiser` the theorem then holds with the
  operators formed on a smaller Dirichlet domain off which `B` vanishes.  The operators of (ii) are
  formed on the Dirichlet domain `W ∪ 𝒵`, at the continuation `U_n` on `𝒩 = W⁺ ∪ 𝒵`, as (i) is.
* **The continuation.**  The identities hold at every continuation of the member which is a base
  of the background field on the support: the moved configuration on the support is then minimal
  for the moved data, and two minimal configurations differ by a gauge transformation
  (`thm:minimiser`(ii) on the support, `DomainSeq.MinimiserUniquenessHyp`).

## References

* Core, `prop:chain-identities`(i), (ii), `def:chain-members`, (H1)–(H3), `prop:comparison`,
  `thm:background-field`(iii), `thm:support`, `lem:support-moved-minimiser`, `eq:chain-box-field`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {G : GaugeGroup N} [CompactSpace G.carrier] {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}

namespace RChoice

variable {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P} {Kd : BackgroundFieldNumbers}
  {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
  {VΛ Vn : GField G (C.cellNum n)} {B₃ : ℝ}

/-! ### The rows of (ii) -/

omit [CompactSpace G.carrier] in
/-- **The rows of (ii) vanish off the boxes** (Core, `prop:chain-identities`(ii): `𝔟_Λ` is
supported on the bonds with an end in `Λ_𝒳`): on a bond of a layer of the new sequence with no end
in `Λ_𝒳`, `𝖵^Λ = 𝖵^n`, if `V_n` equals `V''` on the bonds of `T^{(n)}` with an end in `𝒵` and none
in `Λ_𝒳` (`EqOffTreatedBoxes`, `newData_self_eq_chainBoxData_self`). -/
theorem dataRows_chainBoxData_newData_toLBond_of_notMem
    (hVn : ℓ.EqOffTreatedBoxes P ρ.treated V Vn) {j : ℕ} (hj : j ≤ C.k)
    {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (hρ.chainNewSeq hL).layerBonds j hj)
    (hΛ : b ∉ C.bondsMeeting j hj (ℓ.treatedBoxRegion P ρ.treated)) :
    (hρ.chainNewSeq hL).dataRows (ℓ.chainBoxData P ρ.treated V VΛ) (ρ.newData V Vn)
      ((hρ.chainNewSeq hL).toLBond hj b hb) = 0 := by
  rw [DomainSeq.dataRows_toLBond]
  by_cases hjn : j = n
  · subst hjn
    exact (bondLog_congr rfl (newData_self_eq_chainBoxData_self rfl hVn hΛ)).trans
      (bondLog_self _ b)
  · rw [chainBoxData_of_ne hjn, newData_of_ne hjn, bondLog_self]

omit [CompactSpace G.carrier] in
/-- **The rows of (ii) on the boxes are `-B_Λ`** (Core, `prop:chain-identities`(ii),
`eq:chain-box-field`): on a bond of `T^{(n)}` with an end in `Λ_𝒳`, the rows of `𝖵^Λ` and `𝖵^n`
are `(1/i) log(V^r_Λ V_n⁻¹)`. -/
theorem dataRows_chainBoxData_newData_toLBond_self_of_mem {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ (hρ.chainNewSeq hL).layerBonds n ℓ.ord_le)
    (hΛ : b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P ρ.treated)) :
    (hρ.chainNewSeq hL).dataRows (ℓ.chainBoxData P ρ.treated V VΛ) (ρ.newData V Vn)
      ((hρ.chainNewSeq hL).toLBond ℓ.ord_le b hb) = bondLog VΛ Vn b := by
  rw [DomainSeq.dataRows_toLBond]
  exact bondLog_congr (chainBoxData_self_of_mem hΛ) (newData_self_of_mem
    (Scales.bondsMeeting_mono (AreSmallOld.treatedBoxRegion_subset_treatedRegion hρ) hΛ))

variable [NeZero N] {K' : MinimiserConstants G 𝔟.r C.L}

/-- **The rows of (ii) are bounded by `C_dε₁`** (Core, (H2) and `prop:chain-identities`(ii)): under
(H1)–(H3) the rows of `𝖵^Λ` and `𝖵^n` are bounded by `C_dε₁`: they vanish off the boxes, where
`V_n = V''`, and are `-B_Λ` on them, where `V_n(V^r_Λ)⁻¹` lies in the ball of radius `r_G` about
`1` (H2). -/
theorem ChainHyp.norm_dataRows_chainBoxData_newData_le
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (c : SequenceIndex.LBond (hρ.chainNewSeq hL).toSeqDom) :
    ‖(hρ.chainNewSeq hL).dataRows (ℓ.chainBoxData P ρ.treated V VΛ) (ρ.newData V Vn) c‖ ≤
      Kd.Cd * ε₁ := by
  obtain ⟨⟨⟨j, hj⟩, b, hb⟩, rfl⟩ := (hρ.chainNewSeq hL).layerBondEquiv.surjective c
  have hjk : j ≤ C.k := Nat.le_of_lt_succ hj
  rw [DomainSeq.layerBondEquiv_apply]
  by_cases hm : b ∈ C.bondsMeeting j hjk (ℓ.treatedBoxRegion P ρ.treated)
  · by_cases hjn : j = n
    · subst hjn
      rw [dataRows_chainBoxData_newData_toLBond_self_of_mem hb hm,
        norm_bondLog_swap 𝔟.hr (H.norm_box_sub_one_le hm)]
      exact H.norm_boxField_le b hm
    · rw [DomainSeq.dataRows_toLBond, chainBoxData_of_ne hjn, newData_of_ne hjn, bondLog_self,
        norm_zero]
      exact H.Cd_mul_ε₁_nonneg
  · rw [dataRows_chainBoxData_newData_toLBond_of_notMem H.newField_eq hjk hb hm, norm_zero]
    exact H.Cd_mul_ε₁_nonneg

/-- **The quotients of the data of (ii) lie in the ball of radius `r_G` about `1`** (Core, (H2)):
`𝖵^Λ(c)(𝖵^n(c))⁻¹` is `1` off the boxes, where the two data agree, and `V^r_Λ V_n⁻¹` on them,
whose distance to `1` is that of its inverse `V_n(V^r_Λ)⁻¹` (`norm_box_sub_one_le`). -/
theorem ChainHyp.norm_toLayer_chainBoxData_newData_sub_one_le
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (c : SequenceIndex.LBond (hρ.chainNewSeq hL).toSeqDom) :
    ‖(((ℓ.chainBoxData P ρ.treated V VΛ).toLayer (hρ.chainNewSeq hL) c *
      ((ρ.newData V Vn).toLayer (hρ.chainNewSeq hL) c)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 𝔟.r := by
  obtain ⟨⟨⟨j, hj⟩, ⟨μ, y⟩, hb⟩, rfl⟩ := (hρ.chainNewSeq hL).layerBondEquiv.surjective c
  rw [DomainSeq.layerBondEquiv_apply, Data.toLayer_toLBond, Data.toLayer_toLBond]
  dsimp only
  by_cases hjn : j = n
  · subst hjn
    by_cases hm : (μ, y) ∈ C.bondsMeeting j ℓ.ord_le (ℓ.treatedBoxRegion P ρ.treated)
    · rw [chainBoxData_self_of_mem hm, newData_self_of_mem (Scales.bondsMeeting_mono
        (AreSmallOld.treatedBoxRegion_subset_treatedRegion hρ) hm)]
      have h := H.norm_box_sub_one_le hm
      rw [← LatticePaths.norm_inv_sub_one' (G.unitary _ (Subtype.prop _))] at h
      convert h using 4
    · rw [← newData_self_eq_chainBoxData_self rfl H.newField_eq hm, mul_inv_cancel,
        Units.val_one, sub_self, norm_zero]
      exact 𝔟.hr.pos.le
  · rw [chainBoxData_of_ne hjn, newData_of_ne hjn, mul_inv_cancel, Units.val_one, sub_self,
      norm_zero]
    exact 𝔟.hr.pos.le

/-! ### The rows of (i) -/

/-- **The rows of (i) are bounded by `C_dε₁`** (Core, (H2)): the rows of `𝖵^c` and `𝖵^Λ_𝒴` on the
bonds of the layers of the outer part of the cut sequence are the field `B_1`
(`AreSmallOld.chainOuterField`), which (H2) bounds by `C_dε₁`. -/
theorem ChainHyp.norm_dataRows_chainCutData_chainOuterAverages_le
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (c : SequenceIndex.LBond (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).toSeqDom) :
    ‖(hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).dataRows
      (ℓ.chainCutData P ρ.treated V W₀) (hρ.chainOuterAverages 𝔟 hL V VΛ) c‖ ≤ Kd.Cd * ε₁ := by
  obtain ⟨⟨⟨j, hj⟩, b, hb⟩, rfl⟩ :=
    (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).layerBondEquiv.surjective c
  rw [DomainSeq.layerBondEquiv_apply, DomainSeq.dataRows_toLBond]
  exact H.norm_outerField_le j _ b hb

/-- **The quotients of the data of (i) lie in the ball of radius `r_G` about `1`** (Core, (H2)):
`norm_outer_sub_one_le` at the bonds of the layers of the outer part. -/
theorem ChainHyp.norm_toLayer_chainCutData_chainOuterAverages_sub_one_le
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (c : SequenceIndex.LBond (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).toSeqDom) :
    ‖(((ℓ.chainCutData P ρ.treated V W₀).toLayer
        (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le) c *
      ((hρ.chainOuterAverages 𝔟 hL V VΛ).toLayer
        (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le) c)⁻¹ :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 𝔟.r := by
  obtain ⟨⟨⟨j, hj⟩, b, hb⟩, rfl⟩ :=
    (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).layerBondEquiv.surjective c
  rw [DomainSeq.layerBondEquiv_apply, Data.toLayer_toLBond, Data.toLayer_toLBond]
  exact H.norm_outer_sub_one_le _ hb

namespace ChainHyp

/-! ### The bonds of `𝒴` off `𝒴 ∩ W` -/

/-- **A bond of `𝒴` which is not a bond of `𝒴 ∩ W` has no end in `Ω^n_1`** (Core, the remark after
`def:chain-members`): an end in `𝒵` lies in `Ω_1 ⊂ W`
(`AreSmallOld.treatedRegion_inter_chainOuterRegion_subset`), so that the bond is not a bond of
`W ∪ 𝒵`, which has the collar of the new sequence (`hasCollar_chainNewUnion`).  At the order `0`
every bond of `𝒴` is a bond of `𝒴 ∩ W`, `W` being the torus, so that `n ≥ 1`. -/
theorem notMem_chainNewSeq_Ω_one_of_mem_bondsIn_chainOuterRegion
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) {μ : Fin 4} {y : Site C.size}
    (hb : (μ, y) ∈ bondsIn (ℓ.chainOuterRegion P ρ.treated))
    (hbW : (μ, y) ∉ bondsIn (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support)) :
    1 ≤ n ∧ y ∉ (hρ.chainNewSeq hL).Ω 1 ∧ y + unit _ μ ∉ (hρ.chainNewSeq hL).Ω 1 := by
  have hn : 1 ≤ n := by
    by_contra h0
    rw [ℓ.support_of_ord_eq_zero (by omega), Finset.inter_univ] at hbW
    exact hbW hb
  have hW : ∀ x ∈ ℓ.chainOuterRegion P ρ.treated,
      x ∈ ℓ.support ∪ ℓ.treatedRegion ρ.treated → x ∈ ℓ.support := fun x hxY hx ↦
    (Finset.mem_union.1 hx).elim id fun hxZ ↦ ℓ.Ω_one_subset_support hn
      (hρ.treatedRegion_inter_chainOuterRegion_subset (Finset.mem_inter.2 ⟨hxZ, hxY⟩))
  obtain ⟨hy, hye⟩ := mem_bondsIn.1 hb
  refine ⟨hn, H.hasCollar_chainNewUnion.notMem_Ω_one_of_notMem_bondsIn fun hb' ↦ hbW ?_⟩
  obtain ⟨hy', hye'⟩ := mem_bondsIn.1 hb'
  exact mem_bondsIn.2
    ⟨Finset.mem_inter.2 ⟨hy, hW _ hy hy'⟩, Finset.mem_inter.2 ⟨hye, hW _ hye hye'⟩⟩

/-- **`U_{1,2}` and `U_{n,Λ}` agree on the bonds of `𝒴` off `𝒴 ∩ W`** (Core, the remark after
`def:chain-members`: "on the bonds of `W⁺` which are not bonds of `W` the configuration `U_{1,2}`
is its data, which is that of `V''`"), both continued by their data: such a bond has no end in
`Ω^n_1 = Ω_1 ∪ 𝒵` (`notMem_chainNewSeq_Ω_one_of_mem_bondsIn_chainOuterRegion`), hence none in
`Ω^c_1 ⊂ Ω_1`, so that both members are their data of the layer `0` there
(`extend_background_apply_of_notMem_Ω_one`), and `𝖵^c = 𝖵^Λ = V''` on the bonds of `T^{(0)}`
with no end in `Λ_𝒳 ⊂ 𝒵`. -/
theorem chainCutMember_extend_eq_chainBoxMember_extend
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (HUc : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃) {μ : Fin 4} {y : Site C.size}
    (hb : (μ, y) ∈ bondsIn (ℓ.chainOuterRegion P ρ.treated))
    (hbW : (μ, y) ∉ bondsIn (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support)) :
    (hρ.chainCutMember 𝔟 hL V W₀).extend (ℓ.chainCutData P ρ.treated V W₀).background μ y =
      (hρ.chainBoxMember 𝔟 hL V VΛ).extend (ℓ.chainBoxData P ρ.treated V VΛ).background μ y := by
  obtain ⟨hn, hy, hye⟩ := H.notMem_chainNewSeq_Ω_one_of_mem_bondsIn_chainOuterRegion hb hbW
  have hc : ∀ x, x ∉ (hρ.chainNewSeq hL).Ω 1 →
      x ∉ (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).Ω 1 := fun x hx h ↦ hx <| by
    rw [hρ.chainNewSeq_Ω_one hL hn]
    exact Finset.mem_union_left _ (hρ.chainCutSeq_Ω_one_subset hL _ _ h)
  have hZ : ∀ x, x ∉ (hρ.chainNewSeq hL).Ω 1 → x ∉ ℓ.treatedBoxRegion P ρ.treated := fun x hx h ↦
    hx <| by
      rw [hρ.chainNewSeq_Ω_one hL hn]
      exact Finset.mem_union_right _ (AreSmallOld.treatedBoxRegion_subset_treatedRegion hρ h)
  rw [extend_background_apply_of_notMem_Ω_one (H.isMinimal_chainCutMember HUc).1.2 (hc _ hy)
      (hc _ hye),
    extend_background_apply_of_notMem_Ω_one (H.isMinimal_chainBoxMember HUn).1.2 hy hye,
    Data.background_apply, Data.background_apply, chainBoxData_of_ne (by omega),
    hρ.chainCutData_of_notMem (Nat.zero_le _)]
  rw [Scales.mem_bondsMeeting_zero_cast_iff]
  rintro (h | h)
  exacts [hZ _ hy h, hZ _ hye h]

/-! ### The identities -/

/-- **The identity (ii) of the chain** (Core, `prop:chain-identities`(ii)): under (H1)–(H3), for a
continuation `U` of the new background `U_n` off `W⁺ ∪ 𝒵` which is a base of the background field
of the new sequence on the support `W ∪ 𝒵` for the data `𝖵^n` on the polydisc `‖B‖_∞ ≤ C_dε₁`
(which `thm:background-field` on the supports provides:
`exists_chainBoxMember_eq_of_hasSupportBackgroundField`), there is a gauge transformation `w_2`
with values in `G`, trivial off `Ω^n_1`, such that `U_{n,Λ} = (e^{ia₀𝓗_n(𝔟_Λ)}U)^{w_2}` on the
bonds of `W⁺ ∪ 𝒵`, with `𝓗_n` the background field with the Dirichlet domain `W ∪ 𝒵` at
`(U, J(U))` and `𝔟_Λ` the constraint of `𝖵^Λ` and `𝖵^n`.

**The Dirichlet domain.**  The Core applies `thm:background-field` "to the new sequence with
`V₀ ≔ 𝖵^n` and the base `U_n`", which is given on `W⁺ ∪ 𝒵`, without a set `𝒩` as in
`lem:base-setting` for that Dirichlet domain.  It is read here through the convention at the end of
`thm:support`: the theorem "holds also without a continuation, with the operators … taken with the
Dirichlet domain `W°` … for the functions `B` which vanish on the bonds of the layers that are not
bonds of `W°`", in the form of `lem:support-moved-minimiser` (the same moved minimiser, with the
same bounds).  The field `B = -B_Λ` lives on the bonds of `T^{(n)}` with an end in `Λ_𝒳 ⊂ 𝒵`, whose
neighbourhood lies in `𝒵 ∪ Λ_n` (`AreSmallOld.mem_treatedRegion_or_mem_Λ`), so that the
operators may be formed with the Dirichlet domain `W ∪ 𝒵`, a support of the new sequence
(`AreSmallOld.chainNewUnionSupport`), at the continuation `U_n` on `𝒩 = W⁺ ∪ 𝒵`
(`AreSmallOld.retainedBaseNeighbourhood_chainNewSeq_chainNewSupport`), as (i) is formed with the
Dirichlet domain `𝒴 ∩ W` and `𝒩 = W⁺`.

The rows `𝔟_Λ` lie in the polydisc (`norm_dataRows_chainBoxData_newData_le`): they vanish off the
boxes, where `V_n = V''`, and are `-B_Λ` on them, read with the logarithm of the Core in the ball
of radius `r_G` about `1` (H2).

**The proof.**  `U_{n,Λ}` is the axial minimiser on `W⁺ ∪ 𝒵` (`chainBoxMember`), which is minimal
there by `thm:minimiser` on that support (`HUn`, `ChainHyp.isMinimal_chainBoxMember`); its
restriction to `W ∪ 𝒵` is minimal for `𝖵^Λ` (`ChainHyp.isMinimal_restrict_chainBoxMember`).  The
moved configuration transformed by `w_B` is minimal on `W ∪ 𝒵` for `e^{i𝔟}𝖵^n = 𝖵^Λ`
(`thm:background-field`(iii) at the base), and the two lie in one orbit of `𝒢_𝐁` by
`thm:minimiser`(ii) on `W ∪ 𝒵` (`HU`), with a transformation trivial off `Ω^n_1`
(`DomainSeq.IsSupportBackgroundBase.exists_toSupported_eq_gauge_of_eq_base`).  On a bond of
`W⁺ ∪ 𝒵` which is not a bond of `W ∪ 𝒵` both ends lie off `Ω^n_1` (the collar of `W ∪ 𝒵`), where
`𝓗_n(𝔟_Λ)` vanishes and the transformation is trivial, and `U_{n,Λ}` and `U_n` are their data of
the layer `0` there, both that of `V''`.  The transformation is the composite of the admissible
transformation of the move (`constraintChartMove`) and an element of `𝒢_𝐁`; it takes its values
in `G`, as the Core's `w_2` does. -/
theorem exists_chainBoxMember_eq (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃)
    (HU : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr
      (ℓ.support ∪ ℓ.treatedRegion ρ.treated) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn)
    (hbase : (hρ.chainNewSeq hL).IsSupportBackgroundBase 𝔟.hG
      (ℓ.support ∪ ℓ.treatedRegion ρ.treated) 𝔟.a₀v (ρ.newData V Vn) U (Kd.Cd * ε₁) Kd.B₆) :
    ∃ w : Site (SequenceAverages.N0 (hρ.chainNewSeq hL).toSeqDom) →
        (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) ∧
      (∀ x, x.cast (hρ.chainNewSeq hL).size_eq_N0.symm ∉ (hρ.chainNewSeq hL).Ω 1 → w x = 1) ∧
      (hρ.chainBoxMember 𝔟 hL V VΛ).toSupported (hρ.chainNewSeq hL).toSeqDom
          (hρ.chainNewSeq hL).size_eq_N0 =
        restrictSupport (hρ.chainNewSeq hL).toSeqDom
          (Site.cast (hρ.chainNewSeq hL).size_eq_N0 ''
            ((ℓ.chainNewSupport ρ.treated : Finset (Site C.size)) : Set (Site C.size)))
          (((hρ.chainNewSeq hL).supportMovedConfig 𝔟.hG (ℓ.support ∪ ℓ.treatedRegion ρ.treated)
            (ℓ.chainBoxData P ρ.treated V VΛ) (ρ.newData V Vn) U (Kd.Cd * ε₁) Kd.B₆).gauge w) := by
  have hdev := H.norm_toLayer_chainBoxData_newData_sub_one_le
  refine hbase.exists_toSupported_eq_gauge_of_eq_base HU H.hasCollar_chainNewUnion H.ε₁_pos.le
    H.ε₁_le_a₁v
    (H.isRegularData_box.mono_set (Finset.union_subset_union_left ℓ.support_subset_supportPlus))
    (DomainSeq.dataRows_mem_rowPolydisc 𝔟.hr H.Cd_mul_ε₁_nonneg hdev
      H.norm_dataRows_chainBoxData_newData_le)
    (fun c ↦ (hdev c).trans_lt 𝔟.hr.lt_one) (H.isMinimal_restrict_chainBoxMember HU HUn) ?_
  rintro ⟨μ, y⟩ hb hbW
  obtain ⟨hy, hye⟩ := H.hasCollar_chainNewUnion.notMem_Ω_one_of_notMem_bondsIn hbW
  have hn : 0 ≠ n := by
    rintro h0
    rw [ℓ.support_of_ord_eq_zero h0.symm] at hbW
    exact hbW (mem_bondsIn.2 ⟨Finset.mem_union_left _ (Finset.mem_univ _),
      Finset.mem_union_left _ (Finset.mem_univ _)⟩)
  have hUb : U μ y = (ρ.chainNewMember 𝔟 hL hρ V Vn).extend (ρ.newData V Vn).background μ y := by
    rw [SupportField.extend_of_mem _ _ hb, ← hU]
    rfl
  rw [hUb, extend_background_apply_of_notMem_Ω_one (H.isMinimal_chainBoxMember HUn).1.2 hy hye,
    extend_background_apply_of_notMem_Ω_one (H.isMinimal_chainNewMember HUn).1.2 hy hye,
    Data.background_apply, Data.background_apply, chainBoxData_of_ne hn, RChoice.newData_of_ne hn]

/-- **The identity (i) of the chain on a part of `𝒴`** (Core, `prop:chain-identities`(i)): under
(H1)–(H3), for a set `W₁` between `𝒴 ∩ W` and `𝒴` and a field `U` which agrees with `U_{n,Λ}`,
continued by its data, on the bonds of `W₁` which are not bonds of `𝒴 ∩ W`, and which is a base of
the background field of the outer part of the cut sequence on `𝒴 ∩ W` for the averages `𝖵^Λ_𝒴` of
`U_{n,Λ}` on the polydisc `‖B‖_∞ ≤ C_dε₁`, there is a gauge transformation `w_1` with values in `G`,
trivial off the first domain of the outer part, such that `U_{1,2} = (e^{ia₀𝓗_𝒴(𝔟_1)}U)^{w_1}` on
the bonds of `W₁`, with `𝓗_𝒴` the background field with the Dirichlet domain `𝒴 ∩ W` (the remark
after `def:chain-members`) at the restriction of `(U, J(U))` and `𝔟_1` the constraint of `𝖵^c`
and `𝖵^Λ_𝒴`.

`U_{1,2}` is the axial minimiser of the cut sequence on `W⁺` (`chainCutMember`), which is minimal
there by `thm:minimiser` on that support (`HUc`, `ChainHyp.isMinimal_chainCutMember`); its
restriction to `𝒴 ∩ W` is minimal for `𝖵^c` for the outer part
(`ChainHyp.isMinimal_restrict_chainCutMember`, with `HU`), and `𝖵^c` is regular there with `ε₁`
(`ChainHyp.isRegularData_chainCutData_chainOuter`).  The moved configuration transformed by `w_B`
is minimal on `𝒴 ∩ W` for `e^{i𝔟_1}𝖵^Λ_𝒴 = 𝖵^c` (`thm:background-field`(iii) at the base), and the
two lie in one orbit of `𝒢_𝐁` by `thm:minimiser`(ii) on `𝒴 ∩ W` (`HU`), with a transformation
trivial off the first domain
(`DomainSeq.IsSupportBackgroundBase.exists_toSupported_eq_gauge_of_eq_base`).  On the other bonds
of `W₁`, `U_{1,2}` is `U_{n,Λ}` (`chainCutMember_extend_eq_chainBoxMember_extend`), which is `U`
there. -/
theorem exists_restrict_chainCutMember_eq (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (HUc : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃)
    (HU : (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    {W₁ : Finset (Site C.size)} (hW₁ : W₁ ⊆ ℓ.chainOuterRegion P ρ.treated)
    (hW : ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support ⊆ W₁) {U : GField G C.size}
    (hU : ∀ b ∈ bondsIn W₁, b ∉ bondsIn (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) →
      U b.1 b.2 =
        (hρ.chainBoxMember 𝔟 hL V VΛ).extend (ℓ.chainBoxData P ρ.treated V VΛ).background b.1 b.2)
    (hbase : (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).IsSupportBackgroundBase 𝔟.hG
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.a₀v (hρ.chainOuterAverages 𝔟 hL V VΛ) U
      (Kd.Cd * ε₁) Kd.B₆) :
    ∃ w : Site (SequenceAverages.N0
        (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).toSeqDom) →
        (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) ∧
      (∀ x, x.cast (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).size_eq_N0.symm ∉
        (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).Ω 1 → w x = 1) ∧
      (SupportField.restrict W₁ ((hρ.chainCutMember 𝔟 hL V W₀).extend
          (ℓ.chainCutData P ρ.treated V W₀).background)).toSupported
          (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).toSeqDom
          (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).size_eq_N0 =
        restrictSupport (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).toSeqDom
          (Site.cast (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).size_eq_N0 ''
            (W₁ : Set (Site C.size)))
          (((hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).supportMovedConfig 𝔟.hG
            (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) (ℓ.chainCutData P ρ.treated V W₀)
            (hρ.chainOuterAverages 𝔟 hL V VΛ) U (Kd.Cd * ε₁) Kd.B₆).gauge w) := by
  have hdev := H.norm_toLayer_chainCutData_chainOuterAverages_sub_one_le
  refine hbase.exists_toSupported_eq_gauge_of_eq_base HU H.hasCollar_chainOuterInter H.ε₁_pos.le
    H.ε₁_le_a₁v H.isRegularData_chainCutData_chainOuter
    (DomainSeq.dataRows_mem_rowPolydisc 𝔟.hr H.Cd_mul_ε₁_nonneg hdev
      H.norm_dataRows_chainCutData_chainOuterAverages_le)
    (fun c ↦ (hdev c).trans_lt 𝔟.hr.lt_one) ?_ ?_
  · rw [SupportField.restrict_extend_restrict hW]
    exact H.isMinimal_restrict_chainCutMember HUc HU
  · rintro ⟨μ, y⟩ hb hbW
    rw [SupportField.extend_of_mem _ _ hb]
    exact (H.chainCutMember_extend_eq_chainBoxMember_extend HUc HUn (bondsIn_mono hW₁ hb)
      hbW).trans (hU _ hb hbW).symm

/-- **The identity (i) of the chain** (Core, `prop:chain-identities`(i)): under (H1)–(H3), if
`U_{n,Λ}`, continued off `W⁺ ∪ 𝒵` by its data, is a base of the background field of the outer
part of the cut sequence on `𝒴 ∩ W` for the averages `𝖵^Λ_𝒴` of `U_{n,Λ}` on the polydisc
`‖B‖_∞ ≤ C_dε₁` (which `thm:background-field` on the supports provides:
`exists_chainOuterMember_eq_of_hasSupportBackgroundField`), there is a gauge transformation `w_1`
with values in `G`, trivial off the first domain of the outer part, such that
`U_1 = (e^{ia₀𝓗_𝒴(𝔟_1)}U_{n,Λ})^{w_1}` on the bonds of `𝒴`, with `𝓗_𝒴` the background field with
the Dirichlet domain `𝒴 ∩ W` (the remark after `def:chain-members`) at the restriction of the pair
of `U_{n,Λ}` and `𝔟_1` the constraint of `𝖵^c` and `𝖵^Λ_𝒴`.  `U_1` is the restriction of
`U_{1,2}`, continued off `W⁺` by its datum (`AreSmallOld.chainOuterMember`).

This is `exists_restrict_chainCutMember_eq` on `W₁ = 𝒴`.  The rows `𝔟_1 = B_1` lie in the polydisc
(`norm_dataRows_chainCutData_chainOuterAverages_le`), read with the logarithm of the Core in the
ball of radius `r_G` about `1` (H2).  The transformation is the composite of the admissible
transformation of the move and an element of `𝒢_𝐁`, with values in `G` as the Core's `w_1`. -/
theorem exists_chainOuterMember_eq (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (HUc : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃)
    (HU : (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (hbase : (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).IsSupportBackgroundBase 𝔟.hG
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.a₀v (hρ.chainOuterAverages 𝔟 hL V VΛ)
      ((hρ.chainBoxMember 𝔟 hL V VΛ).extend (ℓ.chainBoxData P ρ.treated V VΛ).background)
      (Kd.Cd * ε₁) Kd.B₆) :
    ∃ w : Site (SequenceAverages.N0
        (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).toSeqDom) →
        (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) ∧
      (∀ x, x.cast (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).size_eq_N0.symm ∉
        (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).Ω 1 → w x = 1) ∧
      (hρ.chainOuterMember 𝔟 hL V W₀).toSupported
          (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).toSeqDom
          (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).size_eq_N0 =
        restrictSupport (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).toSeqDom
          (Site.cast (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).size_eq_N0 ''
            ((ℓ.chainOuterRegion P ρ.treated : Finset (Site C.size)) : Set (Site C.size)))
          (((hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).supportMovedConfig 𝔟.hG
            (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) (ℓ.chainCutData P ρ.treated V W₀)
            (hρ.chainOuterAverages 𝔟 hL V VΛ)
            ((hρ.chainBoxMember 𝔟 hL V VΛ).extend (ℓ.chainBoxData P ρ.treated V VΛ).background)
            (Kd.Cd * ε₁) Kd.B₆).gauge w) :=
  H.exists_restrict_chainCutMember_eq HUc HUn HU subset_rfl Finset.inter_subset_left
    (fun _ _ _ ↦ rfl) hbase

/-- **The identity (i) of the chain at every continuation, on `𝒴 ∩ W⁺`** (Core,
`prop:chain-identities`(i)): as `exists_chainOuterMember_eq`, at every continuation `U` of
`U_{n,Λ}` off `W⁺ ∪ 𝒵` which is a base of the background field of the outer part on `𝒴 ∩ W`,
`U_{1,2} = (e^{ia₀𝓗_𝒴(𝔟_1)}U)^{w_1}` on the bonds of `𝒴 ∩ W⁺`, on which `U` is `U_{n,Λ}`
(`exists_restrict_chainCutMember_eq`).  Off `W⁺` the continuation is free, and so the identity is
not asserted there. -/
theorem exists_restrict_chainCutMember_eq_of_restrict_eq
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (HUc : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃)
    (HU : (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = hρ.chainBoxMember 𝔟 hL V VΛ)
    (hbase : (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).IsSupportBackgroundBase 𝔟.hG
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.a₀v (hρ.chainOuterAverages 𝔟 hL V VΛ) U
      (Kd.Cd * ε₁) Kd.B₆) :
    ∃ w : Site (SequenceAverages.N0
        (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).toSeqDom) →
        (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) ∧
      (∀ x, x.cast (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).size_eq_N0.symm ∉
        (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).Ω 1 → w x = 1) ∧
      (SupportField.restrict (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)
          ((hρ.chainCutMember 𝔟 hL V W₀).extend
            (ℓ.chainCutData P ρ.treated V W₀).background)).toSupported
          (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).toSeqDom
          (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).size_eq_N0 =
        restrictSupport (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).toSeqDom
          (Site.cast (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).size_eq_N0 ''
            ((ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus : Finset (Site C.size)) :
              Set (Site C.size)))
          (((hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).supportMovedConfig 𝔟.hG
            (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) (ℓ.chainCutData P ρ.treated V W₀)
            (hρ.chainOuterAverages 𝔟 hL V VΛ) U (Kd.Cd * ε₁) Kd.B₆).gauge w) := by
  refine H.exists_restrict_chainCutMember_eq HUc HUn HU Finset.inter_subset_left
    (Finset.inter_subset_inter_left ℓ.support_subset_supportPlus) (fun b hb _ ↦ ?_) hbase
  have hb' : b ∈ bondsIn (ℓ.chainNewSupport ρ.treated) :=
    bondsIn_mono (Finset.inter_subset_right.trans Finset.subset_union_left) hb
  rw [SupportField.extend_of_mem _ _ hb', ← hU]
  rfl

/-- **The identity (i) of the chain under `thm:background-field` on the supports** (Core,
`prop:chain-identities`(i) with `thm:support` and the remark after `def:chain-members`): at the
numbers `K'` of `thm:minimiser` from which the numbers of the members come, with
`M_c ≥ L R₂ M₁` (`eq:layer-condition`; `ChainHyp.isOfMinimiser`), the range `R₁` of
`thm:propagators` (`PN`) and the numbers `Kd` of `thm:background-field`, under
`HasSupportBackgroundField` at these numbers, and under `thm:minimiser` on the supports of the
members and of the outer part (`HUc` on `W⁺` for the cut sequence, `HUn` on `W⁺ ∪ 𝒵` for the new
sequence, `HU` on `𝒴 ∩ W` for the outer part), (i) holds: `U_{n,Λ}`, continued by its data, is a
base of the background field of the outer part on `𝒴 ∩ W`
(`ChainHyp.isSupportBackgroundBase_chainOuter`), and `exists_chainOuterMember_eq` applies. -/
theorem exists_chainOuterMember_eq_of_hasSupportBackgroundField
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) {PN : PropagatorNumbers C.L K'.R₂}
    (hS : HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd)
    (HUc : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃)
    (HU : (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃) :
    ∃ w : Site (SequenceAverages.N0
        (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).toSeqDom) →
        (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) ∧
      (∀ x, x.cast (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).size_eq_N0.symm ∉
        (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).Ω 1 → w x = 1) ∧
      (hρ.chainOuterMember 𝔟 hL V W₀).toSupported
          (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).toSeqDom
          (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).size_eq_N0 =
        restrictSupport (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).toSeqDom
          (Site.cast (hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).size_eq_N0 ''
            ((ℓ.chainOuterRegion P ρ.treated : Finset (Site C.size)) : Set (Site C.size)))
          (((hρ.chainOuterSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).supportMovedConfig 𝔟.hG
            (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) (ℓ.chainCutData P ρ.treated V W₀)
            (hρ.chainOuterAverages 𝔟 hL V VΛ)
            ((hρ.chainBoxMember 𝔟 hL V VΛ).extend (ℓ.chainBoxData P ρ.treated V VΛ).background)
            (Kd.Cd * ε₁) Kd.B₆).gauge w) :=
  H.exists_chainOuterMember_eq HUc HUn HU
    (H.isSupportBackgroundBase_chainOuter hS HU HUn (SupportField.restrict_extend _ _))

/-- **The identity (ii) of the chain under `thm:background-field` on the supports** (Core,
`prop:chain-identities`(ii) with `thm:support`): at the numbers `K'` of `thm:minimiser` from which
the numbers of the members come (`ChainHyp.isOfMinimiser`), the range `R₁` of `thm:propagators`
(`PN`) and the numbers `Kd` of `thm:background-field`, under `HasSupportBackgroundField` at these
numbers, (ii) holds at every continuation `U` of `U_n` off `W⁺ ∪ 𝒵`: `U` is a base of the
background field of the new sequence on `W ∪ 𝒵` (`ChainHyp.isSupportBackgroundBase_chainNew`), and
`exists_chainBoxMember_eq` applies. -/
theorem exists_chainBoxMember_eq_of_hasSupportBackgroundField
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) {PN : PropagatorNumbers C.L K'.R₂}
    (hS : HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd)
    (HU : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr
      (ℓ.support ∪ ℓ.treatedRegion ρ.treated) 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUn : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃)
    {U : GField G C.size}
    (hU : SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn) :
    ∃ w : Site (SequenceAverages.N0 (hρ.chainNewSeq hL).toSeqDom) →
        (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) ∧
      (∀ x, x.cast (hρ.chainNewSeq hL).size_eq_N0.symm ∉ (hρ.chainNewSeq hL).Ω 1 → w x = 1) ∧
      (hρ.chainBoxMember 𝔟 hL V VΛ).toSupported (hρ.chainNewSeq hL).toSeqDom
          (hρ.chainNewSeq hL).size_eq_N0 =
        restrictSupport (hρ.chainNewSeq hL).toSeqDom
          (Site.cast (hρ.chainNewSeq hL).size_eq_N0 ''
            ((ℓ.chainNewSupport ρ.treated : Finset (Site C.size)) : Set (Site C.size)))
          (((hρ.chainNewSeq hL).supportMovedConfig 𝔟.hG (ℓ.support ∪ ℓ.treatedRegion ρ.treated)
            (ℓ.chainBoxData P ρ.treated V VΛ) (ρ.newData V Vn) U (Kd.Cd * ε₁) Kd.B₆).gauge w) :=
  H.exists_chainBoxMember_eq HUn HU hU (H.isSupportBackgroundBase_chainNew hS HU HUn hU)

end ChainHyp

end RChoice

end Label

end CoreLean.WilsonLoop
