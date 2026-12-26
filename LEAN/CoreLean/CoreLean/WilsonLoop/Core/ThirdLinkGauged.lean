module

public import CoreLean.WilsonLoop.Core.ExpansionGauged
public import CoreLean.WilsonLoop.Core.ThirdLinkIdentity

/-!
# The third link as a gauged move — `lem:third-link-identity`

Core, `lem:third-link-identity` (`Continuum Limit Drafts/BALABAN_CORE.tex`), the clause that `w` is
the transformation of the gauged move:
`U^{(0)}_n = 𝒢(𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2}); U_{1,2})`, with the gauged move of the sequence of the
label.  The proof is that of `cor:chain-gauged`, with `lem:critical-expansion` in the place of
`thm:background-field`, as `U_{1,2}` is not critical for the sequence of the label.

## Main definitions

* `Label.thirdLinkForm`: the form `𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2})` about a continuation of `U_{1,2}`.

## Main statements

* `Label.RChoice.ChainHyp.background_eq_gauge_gaugedMove`: the identity on the bonds of `W⁺`.
* `Label.AreSmallOld.axialRep_label_apply_eq_one`: `U_{1,2}` is in the axial gauge of the sequence
  of the label at the sites of `𝒲₁` and at those outside `𝒲₃`.
* `Label.RChoice.ChainHyp.background_eq_gaugedMove`: at the bonds with ends of this kind the
  identity holds for `DomainSeq.gaugedMove` itself.

## Implementation notes

* **The normalisation of the gauged move.**  The gauged move of the Core (`def:gauged-move`) has
  trivial transports along the chains of the determining set; `DomainSeq.gaugedMove`, upstream's,
  has those of its base.  The Core's is therefore the transform of `DomainSeq.gaugedMove` by
  `a = axialRep U_{1,2}`, the transformation of `lem:axial-representative` for the sequence of the
  label, and `a = 1` on the determining set.
* **Where `a` can differ from `1`.**  `U_{1,2}` is in the axial gauge of the cut sequence.  In `𝒲₁`
  and outside `𝒲₃` the domains of the label lie in those of the cut sequence
  (`Label.AreSmallOld.mem_chainCutΩ_iff`), so that the chains of the label are beginnings of those
  of the cut sequence and `a = 1`.  Near `∂𝒲₂`, inside `𝒲₃ \ 𝒲₁`, the cut sequence has finer layers
  than the label, and there nothing is known of the transports of `U_{1,2}` along the last steps of
  the chains of the label.
* **The continuation.**  The members are given on `W⁺`.  The statements hold at every continuation
  `U` of `U_{1,2}`, as those of `Core/ChainGauged.lean`; at `Label.AreSmallOld.chainCutField` the
  data of the form are `Label.AreSmallOld.labelDataOn`, and the form is that of
  `Label.RChoice.ChainHyp.exists_background_eq_gauge`.
* **The numbers.**  `hKm` is the condition `CriticalExpansionNumbers.IsMoveSmall` on the numbers of
  `lem:critical-expansion`, which hold at such numbers (`exists_hasCriticalExpansion_isMoveSmall`).

## References

* Core, `lem:third-link-identity`, `cor:chain-gauged`, `def:gauged-move`, `lem:critical-expansion`,
  `lem:admissible-explicit`(iv), `lem:axial-representative`, `lem:chain-sequences`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {N : ℕ} [NeZero N]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {G : GaugeGroup N}
  [CompactSpace G.carrier] {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}

variable (ℓ) in
/-- **The form `𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2})` of the third link** (Core, `lem:third-link-identity`):
the expansion field of the sequence of the label (`DomainSeq.expansionForm`) about a continuation
`U` of `U_{1,2}`, with the averages `𝖵^{(0)}_{1,2}` of `U` as the reference data, at the data
`V₀ = 𝖵^{(0)}` of the label, given on `W⁺` and continued by these averages. -/
def thirdLinkForm (𝔟 : BoundaryParams C G) (V₀ : Data G C.toScales) (U : GField G C.size)
    (r a : ℝ) : Form1 N C.size :=
  ℓ.toDomainSeq.expansionForm 𝔟.hG ℓ.support (Data.averages 𝔟.hr U) U r a
    ((Data.piecewise (fun i hi ↦ C.bondsWithin i hi ℓ.supportPlus) V₀
      (Data.averages 𝔟.hr U)).toLayer ℓ.toDomainSeq)

/-! ### The axial gauge of `U_{1,2}` for the sequence of the label -/

/-- **`U_{1,2}` is in the axial gauge of the sequence of the label in `𝒲₁` and outside `𝒲₃`** (Core,
the proof of `prop:chain-real`, with `lem:chain-sequences`(ii)): the transformation which puts a
continuation of `U_{1,2}` in the axial gauge of the label is trivial at these sites.  There the
domains of the label lie in those of the cut sequence, whose axial gauge `U_{1,2}` has. -/
theorem AreSmallOld.axialRep_label_apply_eq_one {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P 𝒳) {V W₀ : Data G C.toScales} {B₃ : ℝ}
    (HUc : (h𝒳.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (hV : IsRegularData 𝔟.hr (h𝒳.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le) ℓ.supportPlus
      (ℓ.chainCutData P 𝒳 V W₀) 𝔟.a₁v)
    {U : GField G C.size}
    (hU : SupportField.restrict ℓ.supportPlus U = h𝒳.chainCutMember 𝔟 hL V W₀) {x : Site C.size}
    (hx : x ∈ ℓ.chainNbhd P 𝒳 1 ∨ x ∉ ℓ.chainNbhd P 𝒳 3) :
    ℓ.toDomainSeq.axialRep 𝔟.𝔱 𝔟.hr U x = 1 := by
  have hax : (h𝒳.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).IsAxialGauge 𝔟.𝔱 𝔟.hr U := by
    refine (DomainSeq.isAxialGauge_congr HUc.containsΩOneBonds.Ω_one_subset fun c hc ↦
      SupportField.extend_of_mem (ℓ.chainCutData P 𝒳 V W₀).background
        (SupportField.restrict ℓ.supportPlus U) hc).1 ?_
    rw [hU, chainCutMember, HUc.measurableAxialMinimiser_eq]
    exact HUc.isAxialGaugeOn_axialMinimiser 𝔟.𝔱 hV
  refine hax.axialRep_apply_eq_one fun j hj ↦ (h𝒳.mem_chainCutΩ_iff hL 𝔟.M₁_le 𝔟.eMc_add_two_le
    (hx.imp (fun h ↦ ⟨x, h, by simp⟩) id) j).2 (h𝒳.Ω_subset_chainOldΩ j hj)

/-! ### The identity -/

variable {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L}
  {Kd : BackgroundFieldNumbers} {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ}
  {V W₀ V₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)} {B₃ B₃' : ℝ}
  {PN : PropagatorNumbers C.L K'.R₂} {heM₁ : K'.eM₁ ≤ C.mT + C.k}

/-- **The background of the term is the gauged move of `U_{1,2}`** (Core, `lem:third-link-identity`:
`U^{(0)}_n = 𝒢(𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2}); U_{1,2})`), on every bond of `W⁺` and at every
continuation `U` of `U_{1,2}` off `W⁺`.

The right side is the gauged move of `def:gauged-move`, which makes the transports along the chains
of the determining set trivial.  `DomainSeq.gaugedMove` gives them the values which they have for
its base, so that the Core's move is its transform by `a = axialRep U`, the transformation of
`lem:axial-representative` which puts the base in the axial gauge of the label; `a = 1` on the
determining set.  As `U_{1,2}` is in the axial gauge of the cut sequence, `a` can differ from `1`
only near `∂𝒲₂`, at sites of `𝒲₃ \ 𝒲₁`, where the layers of the cut sequence are finer than those of
the label (`AreSmallOld.axialRep_label_apply_eq_one`). -/
theorem RChoice.ChainHyp.background_eq_gauge_gaugedMove
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁) (hn : n ≠ 0)
    (hK : K.c₄' ≤ regAvgSmallConst G 𝔟.r C.L) (hKm : K.IsMoveSmall G C.L)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG)
    (hE : HasCriticalExpansion K' 𝔟.hr 𝔟.hG PN K) (W : ℓ.toDomainSeq.Support K'.eM₁ heM₁ K'.R₂)
    (hW : W.sites = ℓ.support)
    (HU : ℓ.toDomainSeq.MinimiserHyp 𝔟.hr ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUc : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃')
    {U : GField G C.size}
    (hU : SupportField.restrict ℓ.supportPlus U = hρ.chainCutMember 𝔟 hL V W₀)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn ℓ.supportPlus) :
    (ℓ.background 𝔟.toCubeTestParams 𝔟.𝔱 V₀ ⟨b, hb⟩ : GLN) =
      ((ℓ.toDomainSeq.gaugedMove (ℓ.thirdLinkForm 𝔟 V₀ U (2 * α₁) K.a₅) U.toConfig).gauge
        fun x ↦ (ℓ.toDomainSeq.axialRep 𝔟.𝔱 𝔟.hr U x : GLN)) b.1 b.2 := by
  have hV := H₀.isRegularData.mono H.ε₁_le_a₁v
  have hres : SupportField.restrict ℓ.supportPlus U =
      SupportField.restrict ℓ.supportPlus (hρ.chainCutField 𝔟 hL V W₀) :=
    hU.trans AreSmallOld.restrict_chainCutField.symm
  have hbg : ℓ.background 𝔟.toCubeTestParams 𝔟.𝔱 V₀ = axialMinimiser 𝔟.hr ℓ.toDomainSeq
      ℓ.supportPlus 𝔟.hG (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.a₀v 𝔟.a₁v V₀ := by
    rw [background_of_ord_ne_zero _ _ hn, HU.measurableAxialMinimiser_eq, h𝔱]
  have hmin := HU.isMinimal_axialMinimiser (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) hV
  rw [hbg, thirdLinkForm, h𝔱, ← hW]
  refine hE.axialMinimiser_apply_eq_gauge_gaugedMove hK hKm
    (ℓ.fitsBlock_toDomainSeq_of_isOfMinimiser H.isOfMinimiser) W (hW ▸ ℓ.support_subset_supportPlus)
    (ℓ.retainedBaseNeighbourhood_supportPlus le_rfl ℓ.toDomainSeq (fun _ ↦ Subset.rfl) PN
      (H.isOfMinimiser.L_mul_R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM))
      hW.subset)
    HU hα₀ hα₁ (H.isOfMinimiser.M₁_eq ▸ H.isSmall) (hU.symm ▸ H.chainCutMember_mem_label) hV
    (hbg ▸ H₀.background_mem) (fun b hb h₀ h₁ ↦ ?_) (fun i hi b hb hbW ↦ ?_) hb
  · exact (H₀.apply_eq_chainCutField hn HUc H hmin.1.2 hb h₀ h₁).trans
      (congrFun hres ⟨b, hb⟩).symm
  · obtain ⟨h₀, h₁⟩ := Scales.mem_bondsWithin.1 hbW
    have h := (ℓ.containsLayerBlocks_supportPlus.averages_extend_eqOnLayers 𝔟.hr Subset.rfl
      (SupportField.restrict ℓ.supportPlus U) U (hρ.chainCutField 𝔟 hL V W₀)).layer i hi b hb h₀ h₁
    rw [SupportField.extend_restrict, hres, SupportField.extend_restrict] at h
    rw [h]
    exact H₀.norm_sub_one_le i hi b hb hbW

/-- **The background of the term is `DomainSeq.gaugedMove` of `U_{1,2}` away from `∂𝒲₂`** (Core,
`lem:third-link-identity`, as it is used in the proof of `prop:chain-real`): on the bonds of `W⁺`
with each end in `𝒲₁` or outside `𝒲₃`, the identity of `background_eq_gauge_gaugedMove` without the
transformation to the axial gauge, which is trivial at the two ends
(`AreSmallOld.axialRep_label_apply_eq_one`). -/
theorem RChoice.ChainHyp.background_eq_gaugedMove
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁) (hn : n ≠ 0)
    (hK : K.c₄' ≤ regAvgSmallConst G 𝔟.r C.L) (hKm : K.IsMoveSmall G C.L)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG)
    (hE : HasCriticalExpansion K' 𝔟.hr 𝔟.hG PN K) (W : ℓ.toDomainSeq.Support K'.eM₁ heM₁ K'.R₂)
    (hW : W.sites = ℓ.support)
    (HU : ℓ.toDomainSeq.MinimiserHyp 𝔟.hr ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (HUc : (hρ.chainCutSeq hL 𝔟.M₁ 𝔟.M₁_le 𝔟.eMc_add_two_le).MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃')
    {U : GField G C.size}
    (hU : SupportField.restrict ℓ.supportPlus U = hρ.chainCutMember 𝔟 hL V W₀)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn ℓ.supportPlus)
    (hb₀ : b.2 ∈ ℓ.chainNbhd P ρ.treated 1 ∨ b.2 ∉ ℓ.chainNbhd P ρ.treated 3)
    (hb₁ : b.2 + unit _ b.1 ∈ ℓ.chainNbhd P ρ.treated 1 ∨
      b.2 + unit _ b.1 ∉ ℓ.chainNbhd P ρ.treated 3) :
    (ℓ.background 𝔟.toCubeTestParams 𝔟.𝔱 V₀ ⟨b, hb⟩ : GLN) =
      ℓ.toDomainSeq.gaugedMove (ℓ.thirdLinkForm 𝔟 V₀ U (2 * α₁) K.a₅) U.toConfig b.1 b.2 := by
  have hV := H.isRegularData_cut.mono H.ε₁_le_a₁v
  rw [H.background_eq_gauge_gaugedMove H₀ hα₀ hα₁ hn hK hKm h𝔱 hE W hW HU HUc hU hb, Config.gauge,
    AreSmallOld.axialRep_label_apply_eq_one hρ HUc hV hU hb₀,
    AreSmallOld.axialRep_label_apply_eq_one hρ HUc hV hU hb₁]
  simp

end CoreLean.WilsonLoop.Label
