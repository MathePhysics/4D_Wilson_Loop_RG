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
  `U` of `U_{1,2}`, as those of `Core/ChainGauged.lean`.
* **The numbers** are those of `lem:critical-expansion` for which its transformation is that of the
  gauged move (`MinimiserConstants.IsExpansionNumbers`); there are such numbers
  (`exists_hasCriticalExpansion_isMoveSmall`).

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

/-! ### The axial gauge of `U_{1,2}` for the sequence of the label -/

/-- **`U_{1,2}` is in the axial gauge of the sequence of the label in `𝒲₁` and outside `𝒲₃`** (Core,
the proof of `prop:chain-real`, with `lem:chain-sequences`(ii)): the transformation which puts a
continuation of `U_{1,2}` in the axial gauge of the label is trivial at these sites.  There the
domains of the label lie in those of the cut sequence, whose axial gauge `U_{1,2}` has. -/
theorem AreSmallOld.axialRep_label_apply_eq_one {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P 𝒳) {V W₀ : Data G C.toScales} {B₃ : ℝ}
    (HUc : cutSeq[h𝒳, hL, 𝔟].MinimiserUniquenessHyp 𝔟.hr
      ℓ.supportPlus 𝔟.hG 𝔟.a₀v 𝔟.a₁v B₃)
    (hV : IsRegularData 𝔟.hr cutSeq[h𝒳, hL, 𝔟] ℓ.supportPlus
      (ℓ.chainCutData P 𝒳 V W₀) 𝔟.a₁v)
    {U : GField G C.size}
    (hU : SupportField.restrict ℓ.supportPlus U = h𝒳.chainCutMember 𝔟 hL V W₀) {x : Site C.size}
    (hx : x ∈ ℓ.chainNbhd P 𝒳 1 ∨ x ∉ ℓ.chainNbhd P 𝒳 3) :
    ℓ.toDomainSeq.axialRep 𝔟.𝔱 𝔟.hr U x = 1 := by
  have hax : cutSeq[h𝒳, hL, 𝔟].IsAxialGauge 𝔟.𝔱 𝔟.hr U := by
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
  {V W₀ V₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)}
  {PN : PropagatorNumbers C.L K'.R₂} {U : GField G C.size}

/-- **The background of the term is the gauged move of `U_{1,2}`** (Core, `lem:third-link-identity`:
`U^{(0)}_n = 𝒢(𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2}); U_{1,2})`), on every bond of `W⁺` and at every
continuation `U` of `U_{1,2}` off `W⁺`.

The gauged move of `def:gauged-move`, which makes the transports along the chains of the determining
set trivial, is identified with the right side.  `DomainSeq.gaugedMove` gives them the values which
they have for its base, so that the Core's move is its transform by `a = axialRep U`, the
transformation of `lem:axial-representative` which puts the base in the axial gauge of the label;
`a = 1` on the determining set.  As `U_{1,2}` is in the axial gauge of the cut sequence, `a` can
differ from `1` only near `∂𝒲₂`, at sites of `𝒲₃ \ 𝒲₁`, where the layers of the cut sequence are
finer than those of the label (`AreSmallOld.axialRep_label_apply_eq_one`). -/
theorem RChoice.ChainHyp.background_eq_gauge_gaugedMove
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁)
    (hn : n ≠ 0) (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hN : K'.IsExpansionNumbers 𝔟.hr 𝔟.hG PN K)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG)
    (hU : SupportField.restrict ℓ.supportPlus U = hρ.chainCutMember 𝔟 hL V W₀)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn ℓ.supportPlus) :
    (ℓ.background 𝔟.toCubeTestParams 𝔟.𝔱 V₀ ⟨b, hb⟩ : GLN) =
      ((ℓ.toDomainSeq.gaugedMove (ℓ.thirdLinkForm 𝔟 V₀ U (2 * α₁) K.a₅) U.toConfig).gauge
        fun x ↦ (ℓ.toDomainSeq.axialRep 𝔟.𝔱 𝔟.hr U x : GLN)) b.1 b.2 := by
  obtain ⟨W, hW⟩ := H.isOfMinimiser.exists_support_toDomainSeq_eq_support ℓ
  have hX := H.isExpansionSetting_background (PN := PN) H₀ hα₀ hα₁ hn hK hN.c₄'_le hW hU
  rw [background_of_ord_ne_zero _ _ hn, hX.minimiserHyp.measurableAxialMinimiser_eq, h𝔱,
    thirdLinkForm, ← hW]
  exact hN.hasCriticalExpansion.axialMinimiser_apply_eq_gauge_gaugedMove hN.isMoveSmall
    hN.isPos.Cpf_nonneg hN.isPos.B₂_nonneg hX hb

/-- **The background of the term is `DomainSeq.gaugedMove` of `U_{1,2}` away from `∂𝒲₂`** (Core,
`lem:third-link-identity`, as it is used in the proof of `prop:chain-real`): on the bonds of `W⁺`
with each end in `𝒲₁` or outside `𝒲₃`, the identity of `background_eq_gauge_gaugedMove` without the
transformation to the axial gauge, which is trivial at the two ends
(`AreSmallOld.axialRep_label_apply_eq_one`). -/
theorem RChoice.ChainHyp.background_eq_gaugedMove
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) (hα₀ : 0 < α₀) (hα₁ : 0 ≤ α₁)
    (hn : n ≠ 0) (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hN : K'.IsExpansionNumbers 𝔟.hr 𝔟.hG PN K)
    (h𝔱 : 𝔟.𝔱 = TransportRule.mean C.toScales 𝔟.hr 𝔟.hG)
    (hU : SupportField.restrict ℓ.supportPlus U = hρ.chainCutMember 𝔟 hL V W₀)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn ℓ.supportPlus)
    (hb₀ : b.2 ∈ ℓ.chainNbhd P ρ.treated 1 ∨ b.2 ∉ ℓ.chainNbhd P ρ.treated 3)
    (hb₁ : b.2 + unit _ b.1 ∈ ℓ.chainNbhd P ρ.treated 1 ∨
      b.2 + unit _ b.1 ∉ ℓ.chainNbhd P ρ.treated 3) :
    (ℓ.background 𝔟.toCubeTestParams 𝔟.𝔱 V₀ ⟨b, hb⟩ : GLN) =
      ℓ.toDomainSeq.gaugedMove (ℓ.thirdLinkForm 𝔟 V₀ U (2 * α₁) K.a₅) U.toConfig b.1 b.2 := by
  have HUc := H.isOfMinimiser.minimiserUniquenessHyp_chainCutSeq hK hρ hL
  have hV := H.isRegularData_cut.mono H.ε₁_le_a₁v
  rw [H.background_eq_gauge_gaugedMove H₀ hα₀ hα₁ hn hK hN h𝔱 hU hb, Config.gauge,
    AreSmallOld.axialRep_label_apply_eq_one hρ HUc hV hU hb₀,
    AreSmallOld.axialRep_label_apply_eq_one hρ HUc hV hU hb₁]
  simp

end CoreLean.WilsonLoop.Label
