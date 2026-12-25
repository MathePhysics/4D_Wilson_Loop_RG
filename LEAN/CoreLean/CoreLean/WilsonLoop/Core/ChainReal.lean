module

public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.ChainDomains
public import CoreLean.WilsonLoop.Core.ChainGauged
public import CoreLean.WilsonLoop.Core.LinkRestriction

/-!
# The chain at the new background

`prop:chain-real` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`): at the pair of the new
background `U_n`, and with the fields of the identities of the chain, the configurations
`c₃, c₂, c₁` of `def:chain-pair` are the restrictions of the members `U_{n,Λ}`, `U_1` and
`U^{(0)}_n`.  This file proves the statement on the first configuration.

The proof is that of the Core.  The data of the link are the averages of `U_{n,Λ}`: on the inner
bonds `𝖵^Λ` (`prop:chain-domains`(ii)), as the averages of `U_n` are its data, and on the outer
bonds since `U_{n,Λ} = 𝒢(𝓗_n(𝔟_Λ); U_n)` (`cor:chain-gauged`).  The restriction of `U_{n,Λ}` is
minimal for them (`prop:chain-domains`(i)) and in the axial gauge of the localised sequence, so that
it is the minimiser which the link forms (`DomainSeq.exists_linkMinimiser_eq`).

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.IsCentreFor`: a regular centre of a link at which the averages of
  a gauge field can be read.

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.restrict_chainBoxField_eq_axialMinimiser`: the
  restriction of `U_{n,Λ}` to a domain is the minimiser in the axial gauge of the localised
  sequence for the averages of `U_{n,Λ}`.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_firstConfig_eq`: `c₃ = U_{n,Λ}` on the bonds of
  `Y₃ ∩ (W⁺ ∪ 𝒵)`.

## Implementation notes

* **The pair** is that of a continuation `U` of `U_n` to the torus, a base of the background field
  by `thm:background-field` on the supports (`HasSupportBackgroundField`), as in
  `ChainHyp.chainBoxMember_eq_complexAxialMinimiser`; the configurations read it on the support
  only.  The background field `𝓗_n` has the Dirichlet domain `W ∪ 𝒵` of the identity (ii) of the
  chain.
* **The support** is the part of `Y₃` in `W⁺ ∪ 𝒵`, on which the members are formed; see the notes of
  `Core/ChainAtPair.lean`.
* **The averages** of `U_n` are the holomorphic averages, which the pair reads, by the regularity of
  `U_n` with the constant `B₃ε₁` (`exists_fieldAverage_extend_eq_complexAverage`); this is the
  condition `B₃ε₁ ≤ c`.

## References

* Core, `prop:chain-real`, `def:chain-pair`(iii), `cor:chain-gauged`, `prop:chain-domains`(i), (ii),
  `lem:axial-representative`, `thm:support`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField

/-- **A centre of a link at which the averages of `F` can be read** (Core, `prop:chain-real`,
`def:chain-pair`(ii)): the averages of `F` on the layers of the localised sequence are regular on
its support with the constant `ε ≤ a^v_1`, the centre is formed of regular data and their minimal
configuration, and the averages lie in its polydisc, near enough to its data for the logarithms. -/
structure DomainSeq.IsCentreFor {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (Y : Finset (Site S.size)) (a₀v a₁v : ℝ)
    (Z : MinimiserCentre G S) (F : GField G S.size) (ε : ℝ) : Prop where
  /-- The constant of the averages is nonnegative. -/
  nonneg : 0 ≤ ε
  /-- The constant of the averages is at most `a^v_1`. -/
  le : ε ≤ a₁v
  /-- The averages of `F` are regular. -/
  isRegularData : IsRegularData hr D Y (Data.averages hr F) ε
  /-- The centre is regular. -/
  isRegularCentre : D.IsRegularCentre hr hG Y a₀v a₁v Z
  /-- The averages of `F` lie in the polydisc of the centre. -/
  dataRows_mem : D.dataRows (Data.piecewise (fun i hi ↦ S.bondsWithin i hi Y) (Data.averages hr F)
    Z.data) Z.data ∈ RetainedVariational.rowPolydisc G (SequenceIndex.LBond D.toSeqDom) Z.radius
  /-- The averages of `F` lie in the domain of the logarithm at the data of the centre. -/
  norm_lt : ∀ c, ‖(((Data.piecewise (fun i hi ↦ S.bondsWithin i hi Y) (Data.averages hr F)
    Z.data).toLayer D c * (Z.data.toLayer D c)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {G : GaugeGroup N} [CompactSpace G.carrier] {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}

namespace RChoice.ChainHyp

variable [NeZero N] {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L}
  {Kd : BackgroundFieldNumbers} {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ}
  {V W₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)} {B₃ ε : ℝ}
  {Y₃ : Finset (Site C.size)}

/-- **`U_{n,Λ}` on a domain is the minimiser in the axial gauge for its own averages** (Core, the
proof of `prop:chain-real`): its restriction is minimal (`isMinimal_restrict_chainBoxField`) and in
the axial gauge of the new sequence, hence in that of its localisation. -/
theorem restrict_chainBoxField_eq_axialMinimiser
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (HU : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃)
    (HY : (hρ.newSeqOn 𝔟 hL Y₃).MinimiserUniquenessHyp 𝔟.hr (Y₃ ∩ ℓ.chainNewSupport ρ.treated)
      𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (hcolY : (hρ.newSeqOn 𝔟 hL Y₃).HasCollar (Y₃ ∩ ℓ.chainNewSupport ρ.treated))
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 𝔟.a₁v)
    (hreg : IsRegularData 𝔟.hr (hρ.newSeqOn 𝔟 hL Y₃) (Y₃ ∩ ℓ.chainNewSupport ρ.treated)
      (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ)) ε) :
    restrict (Y₃ ∩ ℓ.chainNewSupport ρ.treated) (hρ.chainBoxField 𝔟 hL V VΛ) =
      axialMinimiser 𝔟.hr (hρ.newSeqOn 𝔟 hL Y₃) (Y₃ ∩ ℓ.chainNewSupport ρ.treated) 𝔟.hG 𝔟.𝔱 𝔟.a₀v
        𝔟.a₁v (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ)) := by
  refine HU.restrict_eq_axialMinimiser_of_Ω_subset HY
    (fun i ↦ DomainSeq.localisedSeq_Ω_subset i) (H.isRegularData_box.mono H.ε₁_le_a₁v) ?_
    (hreg.mono hε) (H.isMinimal_restrict_chainBoxField HU HY hcolY hε₀ hε hreg)
  rw [AreSmallOld.restrict_chainBoxField (h𝒳 := hρ), ← HU.measurableAxialMinimiser_eq]
  rfl

/-- **The averages of the new background are the data `𝖵^Λ` off the boxes** (Core, the proof of
`prop:chain-real`: "the averages of `U_n` on the bonds with no end in `Λ_𝒳` are its data, which is
`V''` there"). -/
theorem averages_eq_chainBoxData_of_notMem
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (HU : (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
      𝔟.a₀v 𝔟.a₁v B₃) {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn)
    {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (hρ.chainNewSeq hL).layerBonds j hj)
    (hbW : b ∈ C.bondsWithin j hj (ℓ.chainNewSupport ρ.treated))
    (hbΛ : b ∉ ℓ.chainBoxBonds P ρ.treated j hj) :
    fieldAverage C.toScales 𝔟.hr j hj U b.1 b.2 = ℓ.chainBoxData P ρ.treated V VΛ j b.1 b.2 := by
  have hbW' := Scales.mem_bondsWithin.1 hbW
  have h := (H.isMinimal_chainNewMember HU).1.2 j hj b hb hbW'.1 hbW'.2
  rw [← hU, fieldAverage_apply_congr_of_bondCells C.toScales 𝔟.hr hj b (V' := U)
    fun μ x hx hx' ↦ extend_of_mem _ (restrict _ U) (mem_bondsIn.2
      ⟨HU.containsLayerBlocks j hj b hb hbW'.1 hbW'.2 hx,
        HU.containsLayerBlocks j hj b hb hbW'.1 hbW'.2 hx'⟩)] at h
  rw [h]
  by_cases hjn : j = n
  · subst hjn
    exact newData_self_eq_chainBoxData_self rfl H.newField_eq fun h ↦
      hbΛ (mem_chainBoxBonds.2 ⟨rfl, h⟩)
  · rw [chainBoxData_of_ne hjn, newData_of_ne hjn]

/-- **The first configuration of the chain at the new background is `U_{n,Λ}`** (Core,
`prop:chain-real`, the statement on `c₃`): there is `c > 0`, depending on `G`, `r` and `L`, with the
following property.  Let (H1)–(H3) hold and `thm:background-field` on the supports, let `U` be a
continuation of the new background `U_n`, and let the averages of `U_{n,Λ}` on the layers of the new
sequence localised to `Y₃` be regular with the constant `ε`, where `B₃ε₁, B₃ε ≤ c`.  Let the pair be
that of `U`, with the box fields `V^r_Λ` and with `𝐇₃ = 𝓗_n(𝔟_Λ)`, the background field with the
Dirichlet domain `W ∪ 𝒵`.  Then `c₃ = U_{n,Λ}` on the bonds of `Y₃ ∩ (W⁺ ∪ 𝒵)`, for every regular
centre of the first link at which the averages of `U_{n,Λ}` lie in the polydisc of the centre: "it
does not depend on `𝖣^r`". -/
theorem exists_firstConfig_eq {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)} {B₃ ε : ℝ} {Y₃ : Finset (Site C.size)}
      (_ : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) {PN : PropagatorNumbers C.L K'.R₂},
      HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd →
      𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG →
      (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.support ∪ ℓ.treatedRegion ρ.treated) 𝔟.hG
        𝔟.a₀v 𝔟.a₁v B₃ →
      (hρ.chainNewSeq hL).MinimiserUniquenessHyp 𝔟.hr (ℓ.chainNewSupport ρ.treated) 𝔟.hG
        𝔟.a₀v 𝔟.a₁v B₃ →
      (hρ.newSeqOn 𝔟 hL Y₃).MinimiserUniquenessHyp 𝔟.hr (Y₃ ∩ ℓ.chainNewSupport ρ.treated) 𝔟.hG
        𝔟.a₀v 𝔟.a₁v B₃ →
      (hρ.newSeqOn 𝔟 hL Y₃).HasCollar (Y₃ ∩ ℓ.chainNewSupport ρ.treated) →
      0 ≤ B₃ → B₃ * ε₁ ≤ c → B₃ * ε ≤ c →
      ∀ {U : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn →
      ∀ {Z : ℓ.ChainCentre G},
      (hρ.newSeqOn 𝔟 hL Y₃).IsCentreFor 𝔟.hr 𝔟.hG (Y₃ ∩ ℓ.chainNewSupport ρ.treated) 𝔟.a₀v 𝔟.a₁v
        (hρ.firstLink 𝔟 hL Z) (hρ.chainBoxField 𝔟 hL V VΛ) ε →
      ∀ {A : ℓ.ChainArguments N}, A.config = U.toConfig → A.boxField = VΛ.toConfig →
      A.form₃ = (hρ.chainNewSeq hL).complexAxialForm 𝔟.hG (ℓ.support ∪ ℓ.treatedRegion ρ.treated)
        (ρ.newData V Vn) U (Kd.Cd * ε₁) Kd.B₆
        ((ℓ.chainBoxData P ρ.treated V VΛ).toLayer (hρ.chainNewSeq hL)) →
      ∀ b ∈ bondsIn (Y₃ ∩ ℓ.chainNewSupport ρ.treated),
        hρ.firstConfig 𝔟 hL ℓ.supportPlus Y₃ Z A b.1 b.2 = hρ.chainBoxField 𝔟 hL V VΛ b.1 b.2 := by
  obtain ⟨c₁, hc₁, hlink⟩ := DomainSeq.exists_linkMinimiser_eq hr L
  obtain ⟨c₂, hc₂, havg⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun {C} hCL {n ℓ P 𝔟} h𝔟 {hL ρ hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ
    Vn B₃ ε Y₃} H {PN} hS h𝔱 HW HU HY hcolY hB₃ hε₁c hεc {U} hU {Z} hZ {A} hconf hbox hform b
    hb ↦ ?_⟩
  subst h𝔟
  have hmin := H.restrict_chainBoxField_eq_axialMinimiser HU HY hcolY hZ.nonneg hZ.le
    hZ.isRegularData
  rw [h𝔱] at hmin
  have hUreg : restrict (ℓ.chainNewSupport ρ.treated) U ∈
      regularFields (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated) 𝔟.hG (B₃ * ε₁) := by
    rw [hU, RChoice.chainNewMember, HU.measurableAxialMinimiser_eq]
    exact HU.axialMinimiser_mem_regularFields _ H.ε₁_pos.le H.ε₁_le_a₁v H.isRegularData_new
  refine hlink hCL HY hcolY hZ.isRegularCentre hZ.nonneg hZ.le (hεc.trans (min_le_left _ _)) hB₃
    hZ.isRegularData hmin hZ.dataRows_mem hZ.norm_lt (fun i hi b hb hbY hbD ↦ ?_)
    (fun i hi b hb hbY hbD ↦ ?_) b hb
  · -- the inner bonds
    have hbW := Scales.bondsWithin_mono inter_subset_right hbY
    have hbW' := Scales.mem_bondsWithin.1 hbW
    have hav := H.averages_chainBoxField_of_mem HU hi hbD hbW
    rw [hav, hconf, hbox]
    by_cases hbΛ : b ∈ ℓ.chainBoxBonds P ρ.treated i hi
    · rw [pairBoxData, ComplexData.piecewise_apply_of_mem hi hbΛ, chainBoxData,
        Data.piecewise_apply_of_mem hi hbΛ, ← Data.toComplex_ofLayer, Data.toComplex_apply]
    · rw [pairBoxData, ComplexData.piecewise_apply_of_notMem hi hbΛ,
        Scales.complexAverages_of_le _ hi,
        ← H.averages_eq_chainBoxData_of_notMem HU hU hi hbD hbW hbΛ,
        ← havg hCL _ HU.two_mul_L_le 𝔟.hG (mul_nonneg hB₃ H.ε₁_pos.le)
          (hε₁c.trans (min_le_right _ _)) hUreg rfl U hi b
          (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hbD).1)
          (HU.containsLayerBlocks i hi b hbD hbW'.1 hbW'.2), extend_restrict]
  · -- the outer bonds: `U_{n,Λ}` is the gauged move
    have hbY' := Scales.mem_bondsWithin.1 hbY
    have hcells := HY.containsLayerBlocks i hi b hb hbY'.1 hbY'.2
    rw [hconf, hform]
    intro b' hb'
    have hbS := bondsIn_mono (hcells.trans inter_subset_right) hb'
    rw [← DomainSeq.complexAxialMinimiser,
      ← H.chainBoxMember_eq_complexAxialMinimiser hS h𝔱 HW HU hU hbS, GField.toConfig_apply]
    exact congrArg _ (extend_of_mem _ _ hbS).symm

end RChoice.ChainHyp

end Label

end CoreLean.WilsonLoop
