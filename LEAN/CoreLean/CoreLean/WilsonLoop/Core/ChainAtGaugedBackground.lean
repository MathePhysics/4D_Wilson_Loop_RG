module

public import CoreLean.WilsonLoop.Core.ChainAtNewBackground
public import CoreLean.WilsonLoop.Core.ChainRegularGauge

/-!
# The chain at the new background, for the fields in the gauge of the boxes

`prop:chain-regular` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) gives the hypotheses of
`prop:chain-real` "in the gauge of `def:box-fluctuation`(iv)": at the data `V''^v`, `𝖵^{(0)v}` with
a transformation `v` which is trivial off the boxes.  Here `prop:chain-real` is applied there.  The
hypotheses which carry over (`Core/ChainRegularGauge.lean`) are asked at the fields of the term, and
the conclusion is carried back to them: `U_{n,Λ}` does not see `v`, and the background `U^{(0)}_n`
is transformed by it.

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.exists_chainConfig_gauge_eq`: `prop:chain-real` in the gauge of
  the boxes.

## Implementation notes

* **What is asked in the gauge of the boxes** is what depends on it: the regularity of `𝖵^c` and
  `U_{1,2} ∈ 𝔘(α₀)` (`RChoice.ChainCutHyp`), the bound `α₁` of `lem:third-link-identity`, the
  centres of the second and the third link, and the data of the label.  For the data of the label
  the transformation of `MinimiserConstants.IsStageFieldConstant.exists_gauge_boxes` gives
  `LabelDataHyp`.
* **The member `U_1`** stays that of the transformed data: it is not the transform of `U_1` for the
  data of the term.  It is a configuration inside the chain; the first and the last one do not
  mention it.

## References

* Core, `prop:chain-regular`, `prop:chain-real`, `def:box-fluctuation`(iv), `def:chain-members`,
  `lem:problem-covariance`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The chain at the new background, in the gauge of the boxes** (Core, `prop:chain-real` with the
gauge of `prop:chain-regular`): there is `c > 0`, depending on `G`, `r` and `L`, with the following
property.  Let `v` be a gauge transformation which is trivial off the boxes `Λ_𝒳`.  Let the
hypotheses on `U_n`, `U_{n,Λ}` and `B_1` (`ChainInvariantHyp`) and those of
`lem:third-link-identity` but for the bound `α₁` hold at the data `V''`, `𝖵^{(0)}` of the term, and
those on `U_{1,2}` (`ChainCutHyp`) and the bound `α₁` at `V''^v`, `𝖵^{(0)v}`.  Under the other
hypotheses of `ChainHyp.exists_chainConfig_eq` at the transformed data, `c₃` is the restriction of
`U_{n,Λ}`, the member of the term itself, `c₂` that of `U_1` for `V''^v`, and `c₁` that of the
transform of the background `U^{(0)}_n` of the term by `v` at the centres of the blocks. -/
theorem RChoice.exists_chainConfig_gauge_eq {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
      {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.toBoundaryParams.r C.L} {Kd : BackgroundFieldNumbers}
      {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ α₁' c' : ℝ} {V W₀ V₀ : Data G C.toScales}
      {VΛ Vn : GField G (C.cellNum n)} {eMc : ℕ} {v : Site C.size → G.carrier},
      (∀ x ∉ ℓ.treatedBoxRegion P.toOperationParams ρ.treated, v x = 1) →
      -- the hypotheses which do not see `v`, at the data of the term
      ChainInvariantHyp hρ 𝔫.toBoundaryParams hL K' Kd ε₁ V W₀ VΛ Vn →
      ThirdLinkHyp hρ 𝔫.toBoundaryParams hL ε₁ α₀ α₁' V W₀ V₀ →
      -- those which do, at the transformed data
      ChainCutHyp hρ 𝔫.toBoundaryParams hL ε₁ α₀ (V.gauge v) W₀ →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsWithin i hi ℓ.supportPlus →
          ‖(((V₀.gauge v i b.1 b.2 * (Data.averages 𝔫.toBoundaryParams.hr
            (hρ.chainCutField 𝔫.toBoundaryParams hL (V.gauge v) W₀) i b.1 b.2)⁻¹ : G.carrier) :
              (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ α₁) →
      K.IsSmall C.L (C.L ^ 𝔫.toBoundaryParams.eMc) 𝔫.toBoundaryParams.M₁ α₀ α₁ →
      0 < α₀ → 0 ≤ α₁ → n ≠ 0 →
      -- the theorems at the numbers, and the numbers of the operation
      ∀ {PN : PropagatorNumbers C.L K'.R₂},
      K'.IsChainNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG PN Kd K c c' →
      K'.IsStageSetting 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc c' 𝔫 P n →
      -- the domains, and the averages of the members
      ∀ {Y₁ Y₂ Y₃ : Finset (Site C.size)},
      ℓ.IsChainDomains 𝔫.toBoundaryParams ρ.treated Y₁ Y₂ Y₃ →
      ∀ {ε ε₂ ε₃ : ℝ} {Z : ℓ.ChainCentre G},
      (hρ.newSeqOn 𝔫.toBoundaryParams hL Y₃).IsCentreFor 𝔫.cubeTest.hr 𝔫.cubeTest.hG
        (Y₃ ∩ ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
        (hρ.firstLink 𝔫.toBoundaryParams hL Z) (hρ.chainBoxField 𝔫.toBoundaryParams hL V VΛ) ε₃ →
      (hρ.outerSeqOn 𝔫.toBoundaryParams hL Y₂).IsCentreFor 𝔫.cubeTest.hr 𝔫.cubeTest.hG
        (Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams ρ.treated ∩ ℓ.supportPlus))
        𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v (hρ.secondLink 𝔫.toBoundaryParams hL Z)
        (hρ.chainCutField 𝔫.toBoundaryParams hL (V.gauge v) W₀) ε₂ →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreFor 𝔫.cubeTest.hr 𝔫.cubeTest.hG
        (Y₁ ∩ ℓ.chainNewSupport ρ.treated) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
        (ℓ.thirdLink P.toOperationParams ρ.treated 𝔫.toBoundaryParams Y₁ Z)
        (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 (V₀.gauge v)) ε →
      -- the fields of the term in the components
      ∀ {U : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔫.toBoundaryParams hL hρ V Vn →
      ∀ {R : SignedPerm (Fin 4)} {s : ℝ} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
        {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)}
        {ZX : ∀ X, ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      (∀ X ∈ ℓ.componentsIn ρ.treated Y₁,
        ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox P.toOperationParams X),
            ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V₀ P.depth n b.1 b.2 =
              V n b.1 b.2) →
      (∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
        (hρ X (mem_componentsIn.1 hX).1).LabelDataHyp hL 𝔫 R s (V₀.gauge v) Z.oldField (Θ X)
          (ℓ.boxPairReferenceAt P X 𝔫 R s (z X) (C.complexAverages U.toConfig n))) →
      (∀ X (hX : X ∈ ℓ.componentsIn ρ.treated Y₁),
        (hρ X (mem_componentsIn.1 hX).1).IsLabelDataCentre hL 𝔫 (V₀.gauge v) Z.oldField
          (C.complexAverages U.toConfig n)
          (ℓ.boxPairReferenceAt P X 𝔫 R s (z X) (C.complexAverages U.toConfig n)) (ZX X)) →
      -- the arguments
      ∀ {A : ℓ.ChainArguments N},
      ρ.IsNewBackgroundArguments 𝔫.toBoundaryParams hL hρ Kd K ε₁ α₁ (V.gauge v) W₀ (V₀.gauge v)
        VΛ Vn U A →
      A.HasLabelData (𝒳 := ℓ.componentsIn ρ.treated Y₁) (fun X hX ↦ hρ X (mem_componentsIn.1 hX).1)
        hL 𝔫 ZX (fun X ↦ (ZX X).data.toComplex) (fun X ↦ (ZX X).coord.toForms) →
      (∀ b ∈ bondsIn (Y₃ ∩ ℓ.chainNewSupport ρ.treated),
        hρ.firstConfig 𝔫.toBoundaryParams hL ℓ.supportPlus Y₃ Z A b.1 b.2 =
          hρ.chainBoxField 𝔫.toBoundaryParams hL V VΛ b.1 b.2) ∧
      (∀ b ∈ bondsIn (Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams ρ.treated ∩ ℓ.supportPlus)),
        hρ.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus Y₂ Y₃ Z A b.1 b.2 =
          hρ.chainCutField 𝔫.toBoundaryParams hL (V.gauge v) W₀ b.1 b.2) ∧
      ∀ b ∈ bondsIn (Y₁ ∩ ℓ.chainNewSupport ρ.treated),
        hρ.thirdConfig 𝔫.toBoundaryParams hL ℓ.supportPlus Y₁ Y₂ Y₃ Z A b.1 b.2 =
          (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V₀).gauge (ℓ.toDomainSeq.cellGauge v) b.1 b.2 := by
  obtain ⟨c, hc, h⟩ := ChainHyp.exists_chainConfig_eq hr L
  refine ⟨c, hc, fun {C} hCL {n ℓ P 𝔫} h𝔫 {hL ρ hρ K' Kd K ε₁ α₀ α₁ α₁' c' V W₀ V₀ VΛ Vn eMc v} hv
    H H₀ Hc hα hK hα₀ hα₁ hn {PN} hN hO {Y₁ Y₂ Y₃} hY {ε ε₂ ε₃ Z} hZ₃ hZ₂ hZ₁ {U} hU
    {R s z Θ ZX} hV hD hZX {A} hA hAX ↦ ?_⟩
  have H' := (H.gauge hv).chainHyp Hc hK
  have hε₁ := H'.ε₁_le_a₁v
  obtain ⟨W, hW⟩ := H.isOfMinimiser.exists_support_toDomainSeq_eq_supportPlus ℓ
  have HU := (hW ▸ H.isOfMinimiser.minimiserHyp hO.minimiserSetting.isMinimalOrbit
    𝔫.toBoundaryParams.eMc_le_eM _ W).toMinimiserUniquenessHyp
  have hbox := hρ.chainBoxField_gauge 𝔫.toBoundaryParams hL hv V VΛ
  have h' := h hCL h𝔫 H' (H₀.gauge HU hε₁ v hα) hα₀ hα₁ hn hN hO hY (hbox ▸ hZ₃) hZ₂ hZ₁
    (hU.trans (chainNewMember_gauge 𝔫.toBoundaryParams hL hρ (fun x hx ↦ hv x fun hx' ↦
      hx (hρ.treatedBoxRegion_subset_treatedRegion hx')) V Vn).symm)
    (fun X hX b hb ↦ ?_) hD hZX hA hAX
  · have hbg : ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 (V₀.gauge v) =
        (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V₀).gauge (ℓ.toDomainSeq.cellGauge v) :=
      backgroundField_gauge HU (H₀.isRegularData.mono hε₁) v
    rwa [hbox, hbg] at h'
  -- in the components, off the boxes, neither side sees `v`
  · have hb' := hρ.notMem_bondsMeeting_treatedBoxRegion (mem_componentsIn.1 hX).1 hb
    rw [stageData_gauge, Data.gauge_apply_of_notMem_bondsMeeting hv _ hb',
      Data.gauge_apply_of_notMem_bondsMeeting hv _ hb']
    exact hV X hX b hb

end CoreLean.WilsonLoop.Label
