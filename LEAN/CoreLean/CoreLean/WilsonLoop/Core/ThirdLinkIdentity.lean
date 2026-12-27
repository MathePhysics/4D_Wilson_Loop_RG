module

public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.ExpansionOfMinimiser
public import CoreLean.WilsonLoop.Core.ThirdLinkBase

/-!
# The identity of the third link — `lem:third-link-identity`

Core, `lem:third-link-identity` (`Continuum Limit Drafts/BALABAN_CORE.tex`), the first statement,
`eq:third-link-identity`: the background `U^{(0)}_n` of the term before the operation is
`(e^{ia₀𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2})}U_{1,2})^w`, with the expansion field of the sequence of the
label at the base `U_{1,2}`, which is not critical for this sequence.

## Main definitions

* `Label.thirdLinkForm`: the form `𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2})` about a continuation of `U_{1,2}`.
* `Label.IsThirdLinkSetting`: the order and the numbers of the lemma, with the theorems which it
  uses.

## Main statements

* `Label.RChoice.ChainHyp.isExpansionSetting_background`: `U_{1,2}` and the background of the term
  are in the setting of `HasCriticalExpansion.exists_axialExtend_eq_gauge`.
* `Label.RChoice.ChainHyp.exists_background_eq_gauge`: `eq:third-link-identity`, on the support `W⁺`
  of the label.

## Implementation notes

* **What the lemma has from its context** is the hypothesis `IsThirdLinkSetting`: the order `n ≥ 1`,
  `thm:minimiser` at the numbers, which gives it for the sequence of the label and the cut sequence,
  and `lem:critical-expansion` at the numbers, which `exists_hasCriticalExpansion` proves, with the
  bound on its number `c'₄`.
* **The base** is any continuation `U` of `U_{1,2}` off `W⁺`.  The rows of `𝓗` are read at all bonds
  of the layers of the label, and the source gives `𝖵^{(0)}` on `W⁺` only: off these bonds the data
  are the averages of `U` (`DomainSeq.expansionFormOn`), so that the rows of `𝔟^{(0)}_{1,2}` vanish
  there.
* That `w` is the transformation of the gauged move, so that
  `U^{(0)}_n = 𝒢(𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2}); U_{1,2})`, is
  `Label.RChoice.ChainHyp.background_eq_gauge_gaugedMove` (`Core/ThirdLinkGauged.lean`).
* The vanishing of `𝔟^{(0)}_{1,2}` away from the boxes is
  `Label.RChoice.ChainHyp.principalConstraintField_label_eq_zero` (`Core/ThirdLinkBase.lean`).

## References

* Core, `lem:third-link-identity`, `lem:critical-expansion`, `lem:axial-representative`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedGauge PairConcrete

variable {N : ℕ} [NeZero N]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {G : GaugeGroup N}
  [CompactSpace G.carrier] {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
  {hρ : ρ.TreatsSmallOld P} {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ V₀ : Data G C.toScales}
  {VΛ Vn : GField G (C.cellNum n)}

/-- The sequence of a label is one for the numbers `M₁`, `R₂` of the setting of the chain. -/
theorem fitsBlock_toDomainSeq_of_isOfMinimiser (h : 𝔟.IsOfMinimiser K') (ℓ : Label C n) :
    ℓ.toDomainSeq.FitsBlock C.L K'.eM₁ K'.R₂ := by
  have h₁ : K'.R₂ * C.L ^ K'.eM₁ ≤ C.L ^ C.eM :=
    h.R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM)
  refine ⟨rfl, h.eM₁_le_eM, h₁.trans (Nat.le_mul_of_pos_left _ (by norm_num)), ?_⟩
  refine lt_of_lt_of_le ?_ (h₁.trans (Nat.pow_le_pow_right C.L_pos C.eM_le_mT))
  have h₂ := K'.twentyOne_mul_le_R₂
  have h₃ := C.L_pos
  exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos C.L_pos _)

variable (ℓ) in
/-- **The form `𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2})` of the third link** (Core, `lem:third-link-identity`):
the expansion field of the sequence of the label at data given on `W⁺`
(`DomainSeq.expansionFormOn`) about a continuation `U` of `U_{1,2}`, with the averages
`𝖵^{(0)}_{1,2}` of `U` as the reference data, at the data `V₀ = 𝖵^{(0)}` of the label. -/
def thirdLinkForm (𝔟 : BoundaryParams C G) (V₀ : Data G C.toScales) (U : GField G C.size)
    (r a : ℝ) : Form1 N C.size :=
  ℓ.toDomainSeq.expansionFormOn 𝔟.hr 𝔟.hG ℓ.support ℓ.supportPlus U r a V₀

/-- **The order and the numbers of `lem:third-link-identity`**, with the theorems which the lemma
has from its context (Core): `n ≥ 1`, `α₀ > 0`, `α₁ ≥ 0`, `thm:minimiser` at the numbers `K'` and
`lem:critical-expansion` at the numbers `K`. -/
structure IsThirdLinkSetting (n : ℕ) (𝔟 : BoundaryParams C G) (K' : MinimiserConstants G 𝔟.r C.L)
    (PN : PropagatorNumbers C.L K'.R₂) (K : CriticalExpansionNumbers) (α₀ α₁ : ℝ) : Prop where
  /-- The order is at least `1`. -/
  ord_ne_zero : n ≠ 0
  /-- `α₀ > 0`. -/
  α₀_pos : 0 < α₀
  /-- `α₁ ≥ 0`. -/
  α₁_nonneg : 0 ≤ α₁
  /-- `thm:minimiser` at the numbers. -/
  isMinimalOrbit : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG
  /-- `lem:critical-expansion` at the numbers. -/
  hasCriticalExpansion : HasCriticalExpansion K' 𝔟.hr 𝔟.hG PN K
  /-- `c'₄ ≤ c₂`, as in `prop:relative-average-order`. -/
  c₄'_le : K.c₄' ≤ regAvgSmallConst G 𝔟.r C.L

variable {PN : PropagatorNumbers C.L K'.R₂} {heM₁ : K'.eM₁ ≤ C.mT + C.k}
  {W : ℓ.toDomainSeq.Support K'.eM₁ heM₁ K'.R₂} {U : GField G C.size}

/-- **`U_{1,2}` and the background of the term are in the setting of `lem:critical-expansion`**
(Core, the proof of `lem:third-link-identity`): the background is a minimal configuration for
`𝖵^{(0)}` on `W⁺`, both are regular, they agree off `Ω₁`, and `𝖵^{(0)}` is near the averages of
`U_{1,2}`. -/
theorem RChoice.ChainHyp.isExpansionSetting_background
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) (hS : IsThirdLinkSetting n 𝔟 K' PN K α₀ α₁)
    (hW : W.sites = ℓ.support)
    (hU : SupportField.restrict ℓ.supportPlus U = hρ.chainCutMember 𝔟 hL V W₀) :
    IsExpansionSetting 𝔟.hr 𝔟.hG PN K W ℓ.supportPlus 𝔟.a₀v 𝔟.a₁v K'.B₃ α₀ α₁ (C.L ^ 𝔟.eMc) U V₀
      (ℓ.background 𝔟.toCubeTestParams 𝔟.𝔱 V₀) := by
  have h𝔟 := H.isOfMinimiser
  obtain ⟨W', hW'⟩ := h𝔟.exists_support_toDomainSeq_eq_supportPlus ℓ
  have HU := hW' ▸ h𝔟.minimiserHyp hS.isMinimalOrbit 𝔟.eMc_le_eM _ W'
  have HUc := (h𝔟.minimiserHyp_chainCutSeq hS.isMinimalOrbit hρ hL).toMinimiserUniquenessHyp
  have hV := H₀.isRegularData.mono H.ε₁_le_a₁v
  have hmin : IsMinimal 𝔟.hr ℓ.toDomainSeq ℓ.supportPlus 𝔟.hG 𝔟.a₀v V₀
      (ℓ.background 𝔟.toCubeTestParams 𝔟.𝔱 V₀) := by
    rw [background_of_ord_ne_zero _ _ hS.ord_ne_zero]
    exact HU.isMinimal_measurableAxialMinimiser _ hV
  have hres : SupportField.restrict ℓ.supportPlus U =
      SupportField.restrict ℓ.supportPlus (hρ.chainCutField 𝔟 hL V W₀) :=
    hU.trans AreSmallOld.restrict_chainCutField.symm
  exact {
    c₄'_le := hS.c₄'_le
    fitsBlock := ℓ.fitsBlock_toDomainSeq_of_isOfMinimiser h𝔟
    sites_subset := hW ▸ ℓ.support_subset_supportPlus
    neighbourhood := ℓ.retainedBaseNeighbourhood_supportPlus le_rfl ℓ.toDomainSeq
      (fun _ ↦ Subset.rfl) PN
      (h𝔟.L_mul_R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos 𝔟.eMc_le_eM)) hW.subset
    minimiserHyp := HU
    α₀_pos := hS.α₀_pos
    α₁_nonneg := hS.α₁_nonneg
    isSmall := h𝔟.M₁_eq ▸ H.isSmall
    base_mem := hU.symm ▸ H.chainCutMember_mem_label
    isRegularData := hV
    isMinimal := hmin
    mem_regularFields := H₀.background_mem
    apply_eq := fun b hb h₀ h₁ ↦
      (H₀.apply_eq_chainCutField hS.ord_ne_zero HUc H hmin.1.2 hb h₀ h₁).trans
        (congrFun hres ⟨b, hb⟩).symm
    norm_sub_one_le := fun i hi b hb hbW ↦ by
      obtain ⟨h₀, h₁⟩ := Scales.mem_bondsWithin.1 hbW
      have h := (ℓ.containsLayerBlocks_supportPlus.averages_extend_eqOnLayers 𝔟.hr Subset.rfl
        (SupportField.restrict ℓ.supportPlus U) U (hρ.chainCutField 𝔟 hL V W₀)).layer i hi b hb
          h₀ h₁
      rw [SupportField.extend_restrict, hres, SupportField.extend_restrict] at h
      rw [h]
      exact H₀.norm_sub_one_le i hi b hb hbW }

/-- **`lem:third-link-identity`**, `eq:third-link-identity` (Core): the background `U^{(0)}_n` of
the term is `(e^{ia₀𝓗^{(0)}_{1,2}(𝔟^{(0)}_{1,2})}U_{1,2})^w` on its support, for a gauge
transformation `w`. -/
theorem RChoice.ChainHyp.exists_background_eq_gauge
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn)
    (H₀ : ThirdLinkHyp hρ 𝔟 hL ε₁ α₀ α₁ V W₀ V₀) (hS : IsThirdLinkSetting n 𝔟 K' PN K α₀ α₁)
    (hU : SupportField.restrict ℓ.supportPlus U = hρ.chainCutMember 𝔟 hL V W₀) :
    ∃ w : GaugeTransform G.carrier C.size, ∀ b (hb : b ∈ bondsIn ℓ.supportPlus),
      (ℓ.background 𝔟.toCubeTestParams 𝔟.𝔱 V₀ ⟨b, hb⟩ : GLN) =
        ((AverageHolo.moveC U.toConfig (aC ℓ.toDomainSeq.toSeqDom •
          ℓ.thirdLinkForm 𝔟 V₀ U (2 * α₁) K.a₅)).gauge fun x ↦ (w x : GLN)) b.1 b.2 := by
  obtain ⟨W, hW⟩ := H.isOfMinimiser.exists_support_toDomainSeq_eq_support ℓ
  obtain ⟨u, -, hu⟩ := hS.hasCriticalExpansion.exists_axialExtend_eq_gauge
    (H.isExpansionSetting_background H₀ hS hW hU)
  rw [hW] at hu
  -- `w = v⁻¹u` for the transformation `v` to the axial gauge of the base
  set v := ℓ.toDomainSeq.axialRepOf (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr U
    ((ℓ.background 𝔟.toCubeTestParams 𝔟.𝔱 V₀).extend U)
  refine ⟨v⁻¹ * u, fun b hb ↦ ?_⟩
  have hv := congrFun (DomainSeq.restrict_axialExtend (D := ℓ.toDomainSeq) (hr := 𝔟.hr)
    (hG := 𝔟.hG) (U₀ := U) (U₁ := ℓ.background 𝔟.toCubeTestParams 𝔟.𝔱 V₀)) ⟨b, hb⟩
  have h : (v b.2 : GLN) * (ℓ.background 𝔟.toCubeTestParams 𝔟.𝔱 V₀ ⟨b, hb⟩ : GLN) *
      (v (b.2 + unit _ b.1) : GLN)⁻¹ = _ :=
    (congrArg Subtype.val hv).symm.trans (congrFun (congrFun hu b.1) b.2)
  rw [Config.gauge] at h
  rw [thirdLinkForm, Config.gauge, GaugeTransform.mul_apply, GaugeTransform.mul_apply,
    GaugeTransform.inv_apply, GaugeTransform.inv_apply]
  push_cast
  rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_assoc (v b.2 : GLN)⁻¹, mul_assoc (v b.2 : GLN)⁻¹, ← h]
  group

end Label

end WilsonLoop

end CoreLean
