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
`U^{(0)}_n`.  This file proves the statements on the first and the second configuration; the one on
the third is in `Core/ChainRealThird.lean`, and the proposition for all three in
`Core/ChainAtNewBackground.lean`.

The proof is that of the Core.  The data of the link are the averages of `U_{n,Λ}`: on the inner
bonds `𝖵^Λ` (`prop:chain-domains`(ii)), as the averages of `U_n` are its data, and on the outer
bonds since `U_{n,Λ} = 𝒢(𝓗_n(𝔟_Λ); U_n)` (`cor:chain-gauged`).  The restriction of `U_{n,Λ}` is
minimal for them (`prop:chain-domains`(i)) and in the axial gauge of the localised sequence, so that
it is the minimiser which the link forms (`DomainSeq.exists_linkMinimiser_eq`).  "The argument is
repeated with `U_1` and the outer part of the cut sequence": the data on the inner bonds are `𝖵^c`,
and `U_1 = 𝒢(𝓗_𝒴(𝔟_1); U_{n,Λ})` on the outer ones, with the first configuration for `U_{n,Λ}`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.IsCentreFor`: a regular centre of a link at which the averages of
  a gauge field can be read.

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.restrict_chainBoxField_eq_axialMinimiser`: the
  restriction of `U_{n,Λ}` to a domain is the minimiser in the axial gauge of the localised
  sequence for the averages of `U_{n,Λ}`.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.exists_firstConfig_eq`: `c₃ = U_{n,Λ}` on the bonds of
  `Y₃ ∩ (W⁺ ∪ 𝒵)`.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.restrict_chainCutField_eq_axialMinimiser`,
  `ChainHyp.exists_secondConfig_eq`: the same for `U_1`, `c₂ = U_1` on the bonds of
  `Y₂ ∩ (𝒴 ∩ W⁺)`.
* `CoreLean.WilsonLoop.Label.RChoice.ChainHyp.pairCutData_eq_averages_chainCutField`,
  `ChainHyp.gaugedMove_eq_chainCutField`: the data of the second link on the inner bonds, and its
  gauged move on a domain.

## Implementation notes

* **The pair** is that of a continuation `U` of `U_n` to the torus, a base of the background field
  by `thm:background-field` on the supports (`HasSupportBackgroundField`), as in
  `ChainHyp.chainBoxMember_eq_complexAxialMinimiser`; the configurations read it on the support
  only.  The background field `𝓗_n` has the Dirichlet domain `W ∪ 𝒵` of the identity (ii) of the
  chain.
* **The supports** are the parts of `Y₃` in `W⁺ ∪ 𝒵` and of `Y₂ ∩ 𝒴` in `W⁺`, on which the members
  are formed; see the notes of `Core/ChainAtPair.lean`.
* **`U_1`** is read as `U_{1,2}`, continued by its data (`AreSmallOld.chainCutField`), which is
  `U_1` on the bonds of `𝒴`.
* **The averages** of `U_n` are the holomorphic averages, which the pair reads, by the regularity of
  `U_n` with the constant `B₃ε₁` (`exists_fieldAverage_extend_eq_complexAverage`); this is the
  condition `B₃ε₁ ≤ c`.

## References

* Core, `prop:chain-real`, `def:chain-pair`(i), (iii), (iv), `cor:chain-gauged`,
  `prop:chain-domains`(i), (ii), `lem:axial-representative`, `thm:support`.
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

/-- **The averages of a field are the data `𝖵^Λ` off the boxes** (Core, the proof of
`prop:chain-real`: "the averages of `U_n` on the bonds with no end in `Λ_𝒳` are its data, which is
`V''` there"): on the bonds of the layers of the new sequence in `W⁺ ∪ 𝒵` with no end in `Λ_𝒳`, the
holomorphic averages of `U` are `𝖵^Λ`.  The new background has this property
(`RChoice.ChainHyp.exists_hasChainBoxAverages`). -/
def AreSmallOld.HasChainBoxAverages {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (V : Data G C.toScales) (VΛ : GField G (C.cellNum n))
    (U : Config N C.size) : Prop :=
  ∀ i hi, ∀ b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi,
    b ∈ C.bondsWithin i hi (ℓ.chainNewSupport 𝒳) → b ∉ ℓ.chainBoxBonds P 𝒳 i hi →
      C.complexAverages U i b.1 b.2 =
        (ℓ.chainBoxData P 𝒳 V VΛ i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ)

namespace RChoice.ChainHyp

variable [NeZero N] {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L}
  {Kd : BackgroundFieldNumbers} {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ}
  {V W₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)} {ε : ℝ}
  {Y₂ Y₃ : Finset (Site C.size)}

/-- **`U_{n,Λ}` on a domain is the minimiser in the axial gauge for its own averages** (Core, the
proof of `prop:chain-real`): its restriction is minimal (`isMinimal_restrict_chainBoxField`) and in
the axial gauge of the new sequence, hence in that of its localisation. -/
theorem restrict_chainBoxField_eq_axialMinimiser
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (hY₃ : (C.pi n ℓ.ord_le).IsUnion Y₃)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 𝔟.a₁v)
    (hreg : IsRegularData 𝔟.hr (hρ.newSeqOn 𝔟 hL Y₃) (Y₃ ∩ ℓ.chainNewSupport ρ.treated)
      (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ)) ε) :
    restrict (Y₃ ∩ ℓ.chainNewSupport ρ.treated) (hρ.chainBoxField 𝔟 hL V VΛ) =
      axialMinimiser 𝔟.hr (hρ.newSeqOn 𝔟 hL Y₃) (Y₃ ∩ ℓ.chainNewSupport ρ.treated) 𝔟.hG 𝔟.𝔱 𝔟.a₀v
        𝔟.a₁v (Data.averages 𝔟.hr (hρ.chainBoxField 𝔟 hL V VΛ)) := by
  have HU := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  have HY := H.isOfMinimiser.minimiserHyp_newSeqOn hK hρ hL hY₃
  refine HU.restrict_eq_axialMinimiser_of_restrict_eq HY.toMinimiserUniquenessHyp
    (fun i ↦ DomainSeq.localisedSeq_Ω_subset i) (H.isRegularData_box.mono H.ε₁_le_a₁v) ?_
    (hreg.mono hε) (H.isMinimal_restrict_chainBoxField HU
      HY.toMinimiserUniquenessHyp HY.hasCollar hε₀ hε hreg)
  rw [AreSmallOld.restrict_chainBoxField (h𝒳 := hρ), ← HU.measurableAxialMinimiser_eq]
  rfl

/-- **`U_1` on a domain is the minimiser in the axial gauge for its own averages** (Core, the
proof of `prop:chain-real`), on `Y₂ ∩ (𝒴 ∩ W⁺)`: as `restrict_chainBoxField_eq_axialMinimiser`, for
the outer part of the cut sequence, whose domains lie in those of the cut sequence. -/
theorem restrict_chainCutField_eq_axialMinimiser
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (hY₂ : (C.pi n ℓ.ord_le).IsUnion Y₂)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 𝔟.a₁v)
    (hreg : IsRegularData 𝔟.hr (hρ.outerSeqOn 𝔟 hL Y₂)
      (Y₂ ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus))
      (Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀)) ε) :
    restrict (Y₂ ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus))
        (hρ.chainCutField 𝔟 hL V W₀) =
      axialMinimiser 𝔟.hr (hρ.outerSeqOn 𝔟 hL Y₂)
        (Y₂ ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)) 𝔟.hG 𝔟.𝔱 𝔟.a₀v 𝔟.a₁v
        (Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀)) := by
  have HU := H.isOfMinimiser.minimiserUniquenessHyp_chainCutSeq hK hρ hL
  have HY := H.isOfMinimiser.minimiserHyp_outerSeqOn hK hρ hL hY₂
  refine HU.restrict_eq_axialMinimiser_of_restrict_eq HY.toMinimiserUniquenessHyp
    (fun i ↦ (DomainSeq.localisedSeq_Ω_subset i).trans
      (hρ.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le i))
    (H.isRegularData_cut.mono H.ε₁_le_a₁v) ?_ (hreg.mono hε)
    (H.isMinimal_restrict_chainCutField HU HY.toMinimiserUniquenessHyp HY.hasCollar hε₀ hε hreg)
  rw [AreSmallOld.restrict_chainCutField (h𝒳 := hρ), ← HU.measurableAxialMinimiser_eq]
  rfl

/-- **The averages of the new background are its data `𝖵^n`** (Core, the proof of
`prop:chain-real`: "the averages of `U_n` on the bonds with no end in `Λ_𝒳` are its data"), on all
the bonds of the layers of the new sequence in `W⁺ ∪ 𝒵`. -/
theorem averages_eq_newData
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn)
    {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (hρ.chainNewSeq hL).layerBonds j hj)
    (hbW : b ∈ C.bondsWithin j hj (ℓ.chainNewSupport ρ.treated)) :
    fieldAverage C.toScales 𝔟.hr j hj U b.1 b.2 = ρ.newData V Vn j b.1 b.2 := by
  have HU := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  have hbW' := Scales.mem_bondsWithin.1 hbW
  have h := (H.isMinimal_chainNewMember HU).1.2 j hj b hb hbW'.1 hbW'.2
  rwa [← hU, fieldAverage_apply_congr_of_bondCells C.toScales 𝔟.hr hj b (V' := U)
    fun μ x hx hx' ↦ extend_of_mem _ (restrict _ U) (mem_bondsIn.2
      ⟨HU.containsLayerBlocks j hj b hb hbW'.1 hbW'.2 hx,
        HU.containsLayerBlocks j hj b hb hbW'.1 hbW'.2 hx'⟩)] at h

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The data `𝖵^n` are the data `𝖵^Λ` off the boxes** (Core, `def:chain-members`: `V_n` is `V''`
there), for a field `V_n` after the operation. -/
theorem newData_eq_chainBoxData_of_notMem (hVn : ℓ.EqOffTreatedBoxes P ρ.treated V Vn) {j : ℕ}
    {hj : j ≤ C.k} {b : Fin 4 × Site (C.cellNum j)}
    (hbΛ : b ∉ ℓ.chainBoxBonds P ρ.treated j hj) :
    ρ.newData V Vn j b.1 b.2 = ℓ.chainBoxData P ρ.treated V VΛ j b.1 b.2 := by
  by_cases hjn : j = n
  · subst hjn
    exact newData_self_eq_chainBoxData_self rfl hVn fun h ↦ hbΛ (mem_chainBoxBonds.2 ⟨rfl, h⟩)
  · rw [chainBoxData_of_ne hjn, newData_of_ne hjn]

/-- **The averages of the new background are the data `𝖵^Λ` off the boxes** (Core, the proof of
`prop:chain-real`: "the averages of `U_n` on the bonds with no end in `Λ_𝒳` are its data, which is
`V''` there"). -/
theorem averages_eq_chainBoxData_of_notMem
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn)
    {j : ℕ} (hj : j ≤ C.k) {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ (hρ.chainNewSeq hL).layerBonds j hj)
    (hbW : b ∈ C.bondsWithin j hj (ℓ.chainNewSupport ρ.treated))
    (hbΛ : b ∉ ℓ.chainBoxBonds P ρ.treated j hj) :
    fieldAverage C.toScales 𝔟.hr j hj U b.1 b.2 = ℓ.chainBoxData P ρ.treated V VΛ j b.1 b.2 :=
  (H.averages_eq_newData hK hU hj hb hbW).trans
    (newData_eq_chainBoxData_of_notMem H.newField_eq hbΛ)

/-- **At the new background the averages of the pair are the data `𝖵^n`** (Core, the proof of
`prop:chain-real`: "at the new background the data at the pair is the data of the members"): there
is `c > 0`, depending on `G`, `r` and `L`, such that for `B₃ε₁ ≤ c` the holomorphic averages of a
continuation `U` of `U_n` are the data `𝖵^n` on the bonds of the layers of the new sequence in
`W⁺ ∪ 𝒵` (`averages_eq_newData`). -/
theorem exists_complexAverages_eq_newData {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)}
      (_ : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn), K'.IsMinimalOrbit 𝔟.hr 𝔟.hG →
      K'.B₃ * ε₁ ≤ c → ∀ {U : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn →
      ∀ i (hi : i ≤ C.k), ∀ b ∈ (hρ.chainNewSeq hL).layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.chainNewSupport ρ.treated) →
          C.complexAverages U.toConfig i b.1 b.2 =
            (ρ.newData V Vn i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  obtain ⟨c, hc, havg⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  refine ⟨c, hc, fun {C} hCL {n ℓ P 𝔟} h𝔟 {hL ρ hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn} H hK hεc {U}
    hU i hi b hb hbW ↦ ?_⟩
  subst h𝔟
  have HU := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  have hUreg : restrict (ℓ.chainNewSupport ρ.treated) U ∈
      regularFields (hρ.chainNewSeq hL) (ℓ.chainNewSupport ρ.treated) 𝔟.hG (K'.B₃ * ε₁) := by
    rw [hU, RChoice.chainNewMember, HU.measurableAxialMinimiser_eq]
    exact HU.axialMinimiser_mem_regularFields _ H.ε₁_pos.le H.ε₁_le_a₁v H.isRegularData_new
  have hbW' := Scales.mem_bondsWithin.1 hbW
  rw [Scales.complexAverages_of_le _ hi, ← H.averages_eq_newData hK hU hi hb hbW,
    ← havg hCL _ HU.two_mul_L_le 𝔟.hG (mul_nonneg K'.B₃_nonneg H.ε₁_pos.le) hεc hUreg rfl U hi b
      (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb).1)
      (HU.containsLayerBlocks i hi b hb hbW'.1 hbW'.2), extend_restrict]

/-- **At the new background the averages of the pair are the data `𝖵^Λ` off the boxes**
(Core, the proof of `prop:chain-real`: "at the new background the data at the pair is the data of
the members"): there is `c > 0`, depending on `G`, `r` and `L`, such that for `B₃ε₁ ≤ c` the
holomorphic averages of a continuation `U` of `U_n` are the data `𝖵^Λ`, which is `V''`, on the bonds
of the layers of the new sequence in `W⁺ ∪ 𝒵` with no end in `Λ_𝒳`
(`exists_complexAverages_eq_newData`). -/
theorem exists_hasChainBoxAverages {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)}
      (_ : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn), K'.IsMinimalOrbit 𝔟.hr 𝔟.hG →
      K'.B₃ * ε₁ ≤ c → ∀ {U : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn →
      hρ.HasChainBoxAverages hL V VΛ U.toConfig := by
  obtain ⟨c, hc, havg⟩ := exists_complexAverages_eq_newData hr L
  refine ⟨c, hc, fun {C} hCL {n ℓ P 𝔟} h𝔟 {hL ρ hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn} H hK hεc {U}
    hU i hi b hb hbW hbΛ ↦ ?_⟩
  rw [havg hCL h𝔟 H hK hεc hU i hi b hb hbW, newData_eq_chainBoxData_of_notMem H.newField_eq hbΛ]

/-- **The first configuration of the chain at the new background is `U_{n,Λ}`** (Core,
`prop:chain-real`, the statement on `c₃`): there is `c > 0`, depending on `G`, `r` and `L`, with the
following property.  Let (H1)–(H3) hold, with `thm:minimiser` at the numbers
(`MinimiserConstants.IsMinimalOrbit`) and `thm:background-field` on the supports, let `Y₃` be a
union of cubes of `π_n`, let `U` be a continuation of the new background `U_n`, and let the averages
of `U_{n,Λ}` on the layers of the new sequence localised to `Y₃` be regular with the constant `ε`,
where `B₃ε₁, B₃ε ≤ c`.  Let the pair be that of `U`, with the box fields `V^r_Λ` and with
`𝐇₃ = 𝓗_n(𝔟_Λ)`, the background field with the Dirichlet domain `W ∪ 𝒵`.  Then `c₃ = U_{n,Λ}` on the
bonds of `Y₃ ∩ (W⁺ ∪ 𝒵)`, for every regular centre of the first link at which the averages of
`U_{n,Λ}` lie in the polydisc of the centre: "it does not depend on `𝖣^r`". -/
theorem exists_firstConfig_eq {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)} {ε : ℝ} {Y₃ : Finset (Site C.size)}
      (_ : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) {PN : PropagatorNumbers C.L K'.R₂},
      K'.IsMinimalOrbit 𝔟.hr 𝔟.hG → HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd →
      𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG →
      (C.pi n ℓ.ord_le).IsUnion Y₃ → K'.B₃ * ε₁ ≤ c → K'.B₃ * ε ≤ c →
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
  obtain ⟨c₂, hc₂, havg⟩ := exists_hasChainBoxAverages hr L
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun {C} hCL {n ℓ P 𝔟} h𝔟 {hL ρ hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ
    Vn ε Y₃} H {PN} hK hS h𝔱 hY₃ hε₁c hεc {U} hU {Z} hZ {A} hconf hbox hform b hb ↦ ?_⟩
  subst h𝔟
  have HU := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  have HY := H.isOfMinimiser.minimiserHyp_newSeqOn hK hρ hL hY₃
  have hmin := H.restrict_chainBoxField_eq_axialMinimiser hK hY₃ hZ.nonneg hZ.le
    hZ.isRegularData
  rw [h𝔱] at hmin
  refine (hlink hCL HY.toMinimiserUniquenessHyp HY.hasCollar hZ.isRegularCentre hZ.nonneg hZ.le
    (hεc.trans (min_le_left _ _)) K'.B₃_nonneg hZ.isRegularData hmin hZ.dataRows_mem hZ.norm_lt
    (fun i hi b hb hbY hbD ↦ ?_) (fun i hi b hb hbY hbD ↦ ?_)).2 b hb
  · -- the inner bonds
    have hbW := Scales.bondsWithin_mono inter_subset_right hbY
    have hav := H.averages_chainBoxField_of_mem HU hi hbD hbW
    rw [hav, hconf, hbox]
    by_cases hbΛ : b ∈ ℓ.chainBoxBonds P ρ.treated i hi
    · rw [pairBoxData, ComplexData.piecewise_apply_of_mem hi hbΛ, chainBoxData,
        Data.piecewise_apply_of_mem hi hbΛ, ← Data.toComplex_ofLayer, Data.toComplex_apply]
    · rw [pairBoxData, ComplexData.piecewise_apply_of_notMem hi hbΛ,
        havg hCL rfl H hK (hε₁c.trans (min_le_right _ _)) hU i hi b hbD hbW hbΛ]
  · -- the outer bonds: `U_{n,Λ}` is the gauged move
    have hbY' := Scales.mem_bondsWithin.1 hbY
    have hcells := HY.containsLayerBlocks i hi b hb hbY'.1 hbY'.2
    rw [hconf, hform]
    intro b' hb'
    have hbS := bondsIn_mono (hcells.trans inter_subset_right) hb'
    rw [← DomainSeq.complexAxialMinimiser,
      ← H.chainBoxMember_eq_complexAxialMinimiser hK hS h𝔱 hU hbS, GField.toConfig_apply]
    exact congrArg _ (extend_of_mem _ _ hbS).symm

/-- **On the inner bonds the data `𝖵^c` at the new background are the averages of `U_1`** (Core, the
proof of `prop:chain-real`: "at the new background the data at the pair is the data of the members",
with `prop:chain-domains`(ii)): on the bonds of the layers of the outer part of the cut sequence in
`𝒴 ∩ W⁺`, for a field `U` whose averages are the data `𝖵^Λ` off the boxes, as those of the new
background are (`exists_hasChainBoxAverages`), and for the reference data `W₀` of
`U_{1,2}`.  Where `𝖵^c` is not given anew the bond has no end in `Λ_𝒳`, and `𝖵^c = V'' = 𝖵^Λ`
(`AreSmallOld.notMem_bondsMeeting_treatedBoxRegion_of_chainOuterSeq`). -/
theorem pairCutData_eq_averages_chainCutField
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) {U : GField G C.size}
    (hU : hρ.HasChainBoxAverages hL V VΛ U.toConfig)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ outerSeq[hρ, hL, 𝔟].layerBonds i hi)
    (hbW : b ∈ C.bondsWithin i hi (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)) :
    ℓ.pairCutData P ρ.treated W₀.toComplex U.toConfig i b.1 b.2 =
      Data.averages 𝔟.hr (hρ.chainCutField 𝔟 hL V W₀) i b.1 b.2 := by
  have HU := H.isOfMinimiser.minimiserUniquenessHyp_chainCutSeq hK hρ hL
  rw [H.averages_chainCutField_of_mem HU hi hb hbW, pairCutData, chainCutData]
  by_cases h₁ : b ∈ ℓ.chainBoxBonds P ρ.treated i hi
  · rw [ComplexData.piecewise_apply_of_mem hi h₁, Data.piecewise_apply_of_mem hi h₁,
      Data.toComplex_apply]
  rw [ComplexData.piecewise_apply_of_notMem hi h₁, Data.piecewise_apply_of_notMem hi h₁]
  by_cases h₂ : b ∈ ℓ.chainCutTrivialBonds P ρ.treated i hi
  · rw [ComplexData.piecewise_apply_of_mem hi h₂, Data.piecewise_apply_of_mem hi h₂]
    rfl
  have hΛ := AreSmallOld.notMem_bondsMeeting_treatedBoxRegion_of_chainOuterSeq _ _ hb
    (Scales.bondsWithin_mono inter_subset_left hbW) h₁ h₂
  rw [ComplexData.piecewise_apply_of_notMem hi h₂, Data.piecewise_apply_of_notMem hi h₂,
    hU i hi b (hρ.mem_layerBonds_chainNewSeq_of_chainOuterSeq hL _ _ hb hΛ)
      (Scales.bondsWithin_mono (inter_subset_right.trans subset_union_left) hbW) h₁,
    chainBoxData_of_notMem hi hΛ]

/-- **On a domain the gauged move of the second link is `U_1`** (Core, the proof of
`prop:chain-real`: the gauged move `𝒢(𝐇₂; c₃)` "is there `𝒢(𝓗_𝒴(𝔟_1); U_{n,Λ}) = U_1`, by
`cor:chain-gauged`"): for a union `Y₃` of cubes of `π_n` and a configuration `c₃` which is `U_{n,Λ}`
on the bonds of `Y₃ ∩ (W⁺ ∪ 𝒵)`, on the bonds of `Y₃ ∩ (𝒴 ∩ W⁺)`.  The gauged move is local on
unions of blocks of the outer part (`DomainSeq.gaugedMove_congr`), and `Y₃ ∩ (W⁺ ∪ 𝒵)` is one. -/
theorem gaugedMove_eq_chainCutField (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    {PN : PropagatorNumbers C.L K'.R₂} (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (hS : HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG)
    (hY₃ : (C.pi n ℓ.ord_le).IsUnion Y₃) {c₃ : Config N C.size}
    (hc₃ : ∀ b ∈ bondsIn (Y₃ ∩ ℓ.chainNewSupport ρ.treated),
      c₃ b.1 b.2 = hρ.chainBoxField 𝔟 hL V VΛ b.1 b.2)
    {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn (Y₃ ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus))) :
    outerSeq[hρ, hL, 𝔟].gaugedMove
        (outerSeq[hρ, hL, 𝔟].complexAxialForm 𝔟.hG
          (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) (hρ.chainOuterAverages 𝔟 hL V VΛ)
          (hρ.chainBoxField 𝔟 hL V VΛ) (Kd.Cd * ε₁) Kd.B₆
          ((ℓ.chainCutData P ρ.treated V W₀).toLayer
            outerSeq[hρ, hL, 𝔟])) c₃ b.1 b.2 =
      (hρ.chainCutField 𝔟 hL V W₀).toConfig b.1 b.2 := by
  have HUn := (H.isOfMinimiser.minimiserHyp_chainNewSeq hK hρ hL).toMinimiserUniquenessHyp
  have hblock : outerSeq[hρ, hL, 𝔟].IsBlockUnion
      (Y₃ ∩ ℓ.chainNewSupport ρ.treated) :=
    (DomainSeq.isBlockUnion_of_isUnion ℓ.ord_le (hY₃.of_dvd (C.cells_side_dvd_pi _)) fun x _ ↦
      DomainSeq.sc_le_of_notMem (by
        rw [AreSmallOld.chainOuterSeq_Ω_succ]; exact notMem_empty _)).inter
      (DomainSeq.isBlockUnion_of_Ω_one_subset
        ((hρ.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL _ _ 1).trans
          HUn.containsΩOneBonds.Ω_one_subset))
  rw [DomainSeq.gaugedMove_congr hblock (W' := (hρ.chainBoxField 𝔟 hL V VΛ).toConfig) hc₃
    (fun _ _ ↦ rfl) (bondsIn_mono (inter_subset_inter subset_rfl
      (inter_subset_right.trans subset_union_left)) hb), ← DomainSeq.complexAxialMinimiser,
    GField.toConfig_apply]
  exact (H.chainCutField_eq_complexAxialMinimiser hK hS h𝔱 AreSmallOld.restrict_chainBoxField
    (bondsIn_mono (inter_subset_right.trans inter_subset_left) hb) fun _ ↦ rfl).symm

/-- **The second configuration of the chain at the new background is `U_1`** (Core,
`prop:chain-real`, the statement on `c₂`): there is `c > 0`, depending on `G`, `r` and `L`, with the
following property.  Let the hypotheses of `exists_firstConfig_eq` hold, let `Y₂ ⊆ Y₃` be unions of
cubes of `π_n`, and let the averages of `U_1` on the layers of the outer part of the cut sequence
localised to `Y₂` be regular with the constant `ε₂`, with `B₃ε₂ ≤ c`.  Then `c₂ = U_1` on the bonds
of `Y₂ ∩ (𝒴 ∩ W⁺)`, for every regular centre of the second link at which the averages of `U_1` lie
in the polydisc of the centre.

* **The arguments.**  The hypotheses on `A` are equations: the pair is that of `U`, the box fields
  are `V^r_Λ`, the reference data of the boxes are the data `W₀` of the member `U_{1,2}`,
  `𝐇₃ = 𝓗_n(𝔟_Λ)`, and `𝐇₂ = 𝓗_𝒴(𝔟_1)` is the background field with the Dirichlet domain `𝒴 ∩ W`.
  They hold at the new background, where the objects of `def:box-pair` "are those of the members, by
  the remark after it".
* **The domains.**  The Core has `Y₂^∼ ⊂ Y₃`.  Here `Y₂ ⊆ Y₃` is enough: on the cells of an outer
  bond the gauged move `𝒢(𝐇₂; c₃)` depends on `c₃` on the blocks of the outer part which meet them
  only (`DomainSeq.gaugedMove_congr`), and `Y₃ ∩ (W⁺ ∪ 𝒵)`, on which `c₃ = U_{n,Λ}`, is a union of
  blocks.
* **The support.**  The members are given on their supports, so that the statement is on
  `Y₂ ∩ (𝒴 ∩ W⁺)`, where the Core writes `Y₂ ∩ 𝒴`. -/
theorem exists_secondConfig_eq {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {𝔟 : BoundaryParams C G}, 𝔟.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)} {ε₂ ε₃ : ℝ} {Y₂ Y₃ : Finset (Site C.size)}
      (_ : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) {PN : PropagatorNumbers C.L K'.R₂},
      K'.IsMinimalOrbit 𝔟.hr 𝔟.hG → HasSupportBackgroundField K' 𝔟.hr 𝔟.hG PN Kd →
      𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG →
      (C.pi n ℓ.ord_le).IsUnion Y₂ → (C.pi n ℓ.ord_le).IsUnion Y₃ → Y₂ ⊆ Y₃ →
      K'.B₃ * ε₁ ≤ c → K'.B₃ * ε₃ ≤ c → K'.B₃ * ε₂ ≤ c →
      ∀ {U : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn →
      ∀ {Z : ℓ.ChainCentre G},
      (hρ.newSeqOn 𝔟 hL Y₃).IsCentreFor 𝔟.hr 𝔟.hG (Y₃ ∩ ℓ.chainNewSupport ρ.treated) 𝔟.a₀v 𝔟.a₁v
        (hρ.firstLink 𝔟 hL Z) (hρ.chainBoxField 𝔟 hL V VΛ) ε₃ →
      (hρ.outerSeqOn 𝔟 hL Y₂).IsCentreFor 𝔟.hr 𝔟.hG
        (Y₂ ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)) 𝔟.a₀v 𝔟.a₁v
        (hρ.secondLink 𝔟 hL Z) (hρ.chainCutField 𝔟 hL V W₀) ε₂ →
      ∀ {A : ℓ.ChainArguments N}, A.config = U.toConfig → A.boxField = VΛ.toConfig →
      A.cutReference = W₀.toComplex →
      A.form₃ = (hρ.chainNewSeq hL).complexAxialForm 𝔟.hG (ℓ.support ∪ ℓ.treatedRegion ρ.treated)
        (ρ.newData V Vn) U (Kd.Cd * ε₁) Kd.B₆
        ((ℓ.chainBoxData P ρ.treated V VΛ).toLayer (hρ.chainNewSeq hL)) →
      A.form₂ = outerSeq[hρ, hL, 𝔟].complexAxialForm 𝔟.hG
        (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.support) (hρ.chainOuterAverages 𝔟 hL V VΛ)
        (hρ.chainBoxField 𝔟 hL V VΛ) (Kd.Cd * ε₁) Kd.B₆ ((ℓ.chainCutData P ρ.treated V W₀).toLayer
          outerSeq[hρ, hL, 𝔟]) →
      ∀ b ∈ bondsIn (Y₂ ∩ (ℓ.chainOuterRegion P ρ.treated ∩ ℓ.supportPlus)),
        hρ.secondConfig 𝔟 hL ℓ.supportPlus Y₂ Y₃ Z A b.1 b.2 =
          hρ.chainCutField 𝔟 hL V W₀ b.1 b.2 := by
  obtain ⟨cl, hcl, hlink⟩ := DomainSeq.exists_linkMinimiser_eq hr L
  obtain ⟨cf, hcf, hfirst⟩ := exists_firstConfig_eq hr L
  obtain ⟨ca, hca, havg⟩ := exists_hasChainBoxAverages hr L
  refine ⟨min cl (min cf ca), lt_min hcl (lt_min hcf hca), fun {C} hCL {n ℓ P 𝔟} h𝔟 {hL ρ hρ K' Kd K
    ε₁ α₀ α₁ V W₀ VΛ Vn ε₂ ε₃ Y₂ Y₃} H {PN} hK hS h𝔱 hY₂ hY₃ hYY hε₁c hε₃c hε₂c {U} hU {Z} hZ₃ hZ₂
    {A} hconf hbox hcut hform₃ hform₂ b hb ↦ ?_⟩
  simp only [le_min_iff] at hε₁c hε₃c hε₂c
  -- the first configuration
  have h₃ := hfirst hCL h𝔟 H hK hS h𝔱 hY₃ hε₁c.2.1 hε₃c.2.1 hU hZ₃ hconf hbox hform₃
  subst h𝔟
  have HY₂ := H.isOfMinimiser.minimiserHyp_outerSeqOn hK hρ hL hY₂
  have hmin := H.restrict_chainCutField_eq_axialMinimiser hK hY₂ hZ₂.nonneg hZ₂.le hZ₂.isRegularData
  rw [h𝔱] at hmin
  refine (hlink hCL HY₂.toMinimiserUniquenessHyp HY₂.hasCollar hZ₂.isRegularCentre hZ₂.nonneg hZ₂.le
    hε₂c.1 K'.B₃_nonneg hZ₂.isRegularData hmin hZ₂.dataRows_mem hZ₂.norm_lt
    (fun i hi b hb hbY hbD ↦ ?_) (fun i hi b hb hbY hbD ↦ ?_)).2 b hb
  · -- the inner bonds
    rw [hconf, hcut]
    exact H.pairCutData_eq_averages_chainCutField hK (havg hCL rfl H hK hε₁c.2.2 hU) hbD
      (Scales.bondsWithin_mono inter_subset_right hbY)
  · -- the outer bonds: `U_1` is the gauged move, which is local on the unions of blocks
    have hbY' := Scales.mem_bondsWithin.1 hbY
    have hcells := HY₂.containsLayerBlocks i hi b hb hbY'.1 hbY'.2
    intro b' hb'
    have hbS := bondsIn_mono (hcells.trans (inter_subset_inter hYY subset_rfl)) hb'
    rw [hform₂]
    exact H.gaugedMove_eq_chainCutField hK hS h𝔱 hY₃ h₃ hbS

end RChoice.ChainHyp

end Label

end CoreLean.WilsonLoop
