module

public import CoreLean.WilsonLoop.Core.ChainNewLabelBackground
public import CoreLean.WilsonLoop.Core.WilsonPartReal
public import CoreLean.WilsonLoop.Core.WilsonTailAtTerm

/-!
# The hypotheses of the Wilson tail at the new background

`lem:wilson-tail` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) compares the Wilson part
of a small and old component `X` with its local part.  Its hypotheses on the five minimisers and
their data are `Label.AreSmallOld.IsWilsonTailAt`.  This file proves them at the new background of a
term at which `prop:chain-regular` holds, for the four configurations of `def:wilson-part` at the
new background: `lem:component-hypotheses`(ii) at the real pair `(0, U_n)`.

## Main statements

* `Label.LayerPlaquettesLE.plaqDev_le_newSeqOn`: the bound of the plaquettes in the layers of the
  new label, as a bound in the domains of the new sequence localised to the body.
* `Label.IsSmallOld.IsBoxAt.plaqSmallOn_boxBackgroundAt`: the bound of the plaquettes of the
  background of a box, at every field with the same outer field.
* `Label.RChoice.ChainHyp.averages_eq_newField`: `M^n(U_n) = V_n` in a treated component.
* `Label.RChoice.IsChainRegularTerm.exists_isWilsonTailAt`: the hypotheses of `lem:wilson-tail`.

## References

* Core, `lem:component-hypotheses`(ii), `lem:wilson-tail`, `def:wilson-part`, `prop:chain-real`,
  `prop:history-regular`(ii), `prop:box-general`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open SupportField

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **The plaquettes in the domains of the new sequence localised to a set `Y`** (Core,
`eq:layer-plaquettes-all`, `def:chain-pair`(ii)): if the plaquettes of `U` in the layers of the new
label are at most `β_l ≤ ρ₀`, those in `Y ∩ (W⁺ ∪ 𝒵) ∩ Ω_j` are at most `ρ₀(a₀/a_j)²`.  This is the
bound (E1) of `lem:two-minimisers`(i) for `F = U_n`. -/
theorem LayerPlaquettesLE.plaqDev_le_newSeqOn {P : OperationParams} {ρ : ℓ.RChoice}
    (hρ : ρ.TreatsSmallOld P) (hL : 28 ≤ C.L) (𝔟 : BoundaryParams C G) {hLR : 27 < C.L * C.R n}
    {U : GField G C.size} {β : ℕ → ℝ} (h : (ℓ.rLabel ρ hLR).LayerPlaquettesLE U β) {ρ₀ : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (hβ : ∀ l ≤ n, β l ≤ ρ₀) {Y : Finset (Site C.size)} {j : ℕ} {x : Site C.size}
    {ν κ : Fin 4}
    (hx : plaqCorners x ν κ ⊆ (Y ∩ ℓ.chainNewSupport ρ.treated) ∩ (hρ.newSeqOn 𝔟 hL Y).Ω j) :
    (plaqDev U (x, ν, κ) : ℝ) ≤ ρ₀ * (C.spacing 0 / C.spacing j) ^ 2 := by
  refine h.plaqDev_le hρ₀ hβ (hx.trans (inter_subset_inter ?_ ?_))
  · rw [hρ.supportPlus_rLabel hLR]
    exact inter_subset_right
  · exact (DomainSeq.localisedSeq_Ω_subset j).trans
      (congrArg (fun D ↦ D.Ω j) (hρ.rLabel_toDomainSeq_eq_chainNewSeq hL ρ rfl hLR)).ge

variable [CompactSpace G.carrier] [NeZero N] {P : ROperationParams} {𝔫 : StageNumbers C G}
  {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The plaquettes of the background of a box** (Core, `prop:box-general`(i)): if the box of `X`
is at the field `Vt` (`IsBoxAt`), the plaquettes in `X` of the background `V^r_Λ` at every field
which is `Vt` on the bonds in `X` with no end in the box are at most `ε_p`. -/
theorem IsSmallOld.IsBoxAt.plaqSmallOn_boxBackgroundAt {hX : ℓ.IsSmallOld P.toOperationParams X}
    {R : SignedPerm (Fin 4)} {s B₃ ϑ εp εb α : ℝ} {z : BoxPairCentre C n G}
    {Vt Vn : GField G (C.cellNum n)} (H : hX.IsBoxAt hL 𝔫 R s B₃ ϑ εp εb α z Vt)
    (hVn : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), Vn b.1 b.2 = Vt b.1 b.2) :
    C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) εp
      (ℓ.boxBackgroundAt P X 𝔫 R s Vn) := by
  have hbox := H.boxBackgroundProperty
  refine (Scales.plaqSmallOn_congr (V' := ℓ.boxBackgroundAt P X 𝔫 R s Vt) fun b hb ↦ ?_).2
    (hbox.plaqSmallOn _ _)
  by_cases hbΛ : b ∈ ℓ.treatedBoxBonds P X
  · exact hX.boxBackgroundAt_congr_of_outerBonds
      (hbox.hasBoxBackground_of_isFreeDataRegion hX.isFreeDataRegion _) hVn hbΛ
  · exact (CubeTestParams.boxBackground_mem_extensions b hbΛ).trans
      ((hVn b (Scales.mem_outerBonds.2 ⟨Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb, hbΛ⟩)).trans
        (CubeTestParams.boxBackground_mem_extensions b hbΛ).symm)

namespace RChoice

variable {ρ : ℓ.RChoice}

/-- **`M^n(U_n) = V_n` in a treated component** (Core, the proof of `lem:wilson-part`), for the real
averages of a continuation `U` of the new background. -/
theorem ChainHyp.averages_eq_newField {𝔟 : BoundaryParams C G}
    {hρ : ρ.TreatsSmallOld P.toOperationParams} {K' : MinimiserConstants G 𝔟.r C.L}
    {Kd : BackgroundFieldNumbers} {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ}
    {V W₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)}
    (H : ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn) (hK : K'.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    {U : GField G C.size}
    (hU : restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn)
    (hX : X ∈ ρ.treated) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) :
    Data.averages 𝔟.hr U n b.1 b.2 = Vn b.1 b.2 := by
  have hbX := Scales.mem_bondsWithin.1 hb
  have hin : b ∈ (hρ.chainNewSeq hL).layerBonds n ℓ.ord_le :=
    (DomainSeq.mem_layerBonds _).2 ⟨.inl (hρ.unionSites_subset_chainNewSeq_Ω hL hX hbX.1),
      by simp [AreSmallOld.chainNewSeq_Ω_succ]⟩
  rw [Data.averages_apply_of_le _ _ ℓ.ord_le, H.averages_eq_newData hK hU ℓ.ord_le hin
    (Scales.bondsWithin_mono ((unionSites_subset_treatedRegion hX).trans subset_union_right) hb),
    newData_self_of_mem (Scales.mem_bondsMeeting.2
      (.inl (unionSites_subset_treatedRegion hX hbX.1)))]

/-- **The hypotheses of `lem:wilson-tail` at the new background** (Core,
`lem:component-hypotheses`(ii), at the real pair `(0, U_n)`): there is `c > 0`, depending on `G`,
`r_G` and `L`, with the following property.  Let `prop:chain-regular` hold at the fields of a term
(`IsChainRegularTerm`), with the bound `α₁` of the third link (`HasThirdLinkBound`) and the numbers
of the chain.  Let `V_n` be a field after the operation, `U` a continuation of the new background
`U_n`, `X` a treated component and `𝒵` a centre of the body there, at which the configurations of
`def:wilson-part` have their values (`HasNewBackgroundConfigs`, `lem:wilson-part`).  Suppose further

* the data `𝖵^{(0)}_X` are regular with `2a_⋆` (`hlabel`, `lem:operation-tests`;
  `MinimiserConstants.IsOperationTestsConstants.isRegularData_labelSeqOn`);
* the plaquettes of the background `U^{(0)}_n` of the term in the layers of the label, and those of
  `U` in the layers of the new label, are at most `β_l ≤ ρ₀` (`prop:history-regular`(ii));
* `L²ρ₀ ≤ a_⋆` and `ε_p ≤ 2a_⋆ ≤ a^v_1`, for the bound `ε_p` of `prop:box-general`(i).

Then the hypotheses `IsWilsonTailAt` hold with `b = 0`, as the data agree on the shell, and
`t = 2L²B₃a_⋆`, for the gauge field `F = U`, `c₁` the transform of `U^{(0)}_n` by `v` at the centres
of the blocks, `c₃^full = U`, `c^{(0)}_X`, `U^r_0` and `U_{n,X}(V_n)`.

The estimates of the tail read these conditions at the field `u • V_n` of the new term, where `u` is
the transformation of `V_n` into the gauges of the boxes of the first class
(`Label.RChoice.firstBoxGauge`): this is a field after the operation for the data of the old fields
(`DensityTerm.ComponentForm.ROperationData.isOperationField_smul`). -/
theorem IsChainRegularTerm.exists_isWilsonTailAt {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L}
      {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
      {Kc : CriticalExpansionNumbers} {eMc : ℕ} {ε₁ α₀ α₁ a c' : ℝ}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s B₃ ϑ εp εb α : ℝ}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
      {V W₀ : Data G C.toScales} {v : Site C.size → G.carrier}
      {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)},
      0 < a → a ≤ ε₁ → K'.B₃ * a ≤ α₀ →
      IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ εp εb α a z Vt V K' Kd ε₁ α₀ Θ v W₀ →
      HasThirdLinkBound hρ 𝔫.toBoundaryParams hL
        ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
        α₁ →
      ∀ {PN : PropagatorNumbers C.L K'.R₂},
      K'.IsChainNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG PN Kd Kc c c' →
      K'.IsStageSetting 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc c' 𝔫 P n →
      Kc.IsSmall C.L (C.L ^ 𝔫.cubeTest.eMc) K'.M₁ α₀ α₁ →
      ∀ {Vn : GField G (C.cellNum n)}, ρ.IsOperationField (P := P) 𝔫 R s V Vn →
      ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) {U : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
        (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn →
      ∀ {ε ε' : ℝ} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
      IsNewBackgroundBodyCentre hρ hL 𝔫 R s z Kd ε ε'
        ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
        (ρ.boxesBackground 𝔫 R s P Vt) Vn U X 𝒵 →
      (∀ {W : Data G C.toScales}, (hρ X hX).RecoversStages hL 𝔫 (V.gauge v) W →
        IsRegularData 𝔫.cubeTest.hr
          (ℓ.labelSeqOn 𝔫.toBoundaryParams ((C.pi n ℓ.ord_le).unionSites X))
          ((C.pi n ℓ.ord_le).unionSites X)
          ((hρ X hX).realLabelData hL 𝔫 W ((hρ X hX).labelCoordinates hL 𝔫 (V.gauge v)) 0)
          (2 * P.aStar)) →
      ∀ {hLR : 27 < C.L * C.R n} {β : ℕ → ℝ} {ρ₀ : ℝ}, 0 ≤ ρ₀ → (∀ l ≤ n, β l ≤ ρ₀) →
      ℓ.LayerPlaquettesLE (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V) β →
      (ℓ.rLabel ρ hLR).LayerPlaquettesLE U β → (C.L : ℝ) ^ 2 * ρ₀ ≤ P.aStar →
      εp ≤ 2 * P.aStar → 2 * P.aStar ≤ 𝔫.cubeTest.a₁v →
      ∀ {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
        {H₁ H₂ H₃ : Form1 N C.size}, HasNewBackgroundConfigs hρ hL 𝔫 R s V v Vn U X 𝒵 f H₁ H₂ H₃ →
      hρ.IsWilsonTailAt hL 𝔫.toBoundaryParams X P.aStar 0 (2 * (C.L : ℝ) ^ 2 * K'.B₃ * P.aStar) U
        ((ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V).gauge (ℓ.toDomainSeq.cellGauge v)) U
        (((hρ X hX).realLabelConfig hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0).extend 1)
        ((ℓ.boxMinimiserAt P X 𝔫 (R X) s Vn).extend 1)
        ((𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) Vn).extend 1)
        (Data.averages 𝔫.cubeTest.hr
          ((ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V).gauge (ℓ.toDomainSeq.cellGauge v)))
        ((hρ X hX).realLabelData hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0)
        (ℓ.boxBackgroundAt P X 𝔫 (R X) s Vn) (hρ.bodyConfig hL 𝔫 R s X 𝒵 U.toConfig f H₁ H₂ H₃)
        (hρ.fullConfig hL 𝔫 X 𝒵 U.toConfig) (𝒵.boxConfig 𝔫 R s X U.toConfig)
        (𝒵.freeConfig 𝔫 X U.toConfig) := by
  obtain ⟨c, hc, Hagree⟩ := exists_wilsonTailDataAgree (G := G) hr L
  refine ⟨c, hc, ?_⟩
  intro C hCL n ℓ P 𝔫 h𝔫 hL ρ hρ K' Kd Kc eMc ε₁ α₀ α₁ a c' R s B₃ ϑ εp εb α z Vt V W₀ v Θ ha haε
    haα H hthird PN hN hO hK Vn hVn X hX U hU ε ε' 𝒵 H𝒵 hlabel hLR β ρ₀ hρ₀ hβ hbg hnew hρa hεp ha₁
    f H₁ H₂ H₃ HW
  have Hc := H.chainHyp hK hVn
  have h𝔟 := Hc.isOfMinimiser
  have hmin := hO.minimiserSetting.isMinimalOrbit
  have haa := haε.trans Hc.ε₁_le_a₁v
  have hZ := H𝒵.chain.isLabelDataCentre X
    (by rw [hρ.componentsIn_bodyDomain hX (Nat.zero_le 3)]; exact mem_singleton_self X)
  obtain ⟨hR, hA⟩ := Hagree hCL h𝔫 ha haε haα H hthird hN hO hK hVn hX hU (F := V)
    (fun _ _ _ _ _ ↦ rfl) hZ
  have hU' := hU.trans H.chainNewMember_gauge.symm
  have hVt := fun b ↦ H.newField_eq_field (b := b) hVn hX
  -- the five data are regular with `2a_⋆`
  have hreg := hρ.wilsonTailRegular h𝔟 hmin hX hA (hZ.coord_eq ▸ hlabel hR) hρ₀
    (fun j _ x ν κ hx ↦ hnew.plaqDev_le_newSeqOn hρ hL _ hρ₀ hβ hx)
    (fun j _ x ν κ hx ↦ (hbg.gauge _).plaqDev_le hρ₀ hβ hx) hρa ha₁
    ((H.isInGaugeOfBoxes.isBoxAt X hX).plaqSmallOn_boxBackgroundAt hVt) hεp
  -- so the five configurations are minimisers in the axial gauge
  have hbgv := H.backgroundField_gauge hmin hVn haa
  have hV' : IsRegularData 𝔫.cubeTest.hr ℓ.toDomainSeq ℓ.supportPlus (V.gauge v)
      𝔫.cubeTest.a₁v := (isRegularData_gauge_iff _ _ _ _ _ _).2 (H.isRegularData.mono haa)
  have hM := Hc.wilsonTailMinimisers hO.minimiserSetting hO.usesMeanTransports hV' hU' hX ha₁
    (hbgv ▸ hreg)
  have hfree : 𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (Data.averages 𝔫.cubeTest.hr U n) = 𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le _ Vn :=
    ((hρ X hX).isFreeLocal 𝔫.cubeTest 𝔫.𝔱).freeMinimiser_congr fun b hb ↦
      Hc.averages_eq_newField hmin hU' hX (Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb)
  rw [hbgv, hfree] at hM
  exact hreg.isWilsonTailAt h𝔟 hmin P.aStar_pos.le ha₁ hA hM hX HW.body_eq
    (fun _ _ ↦ by rw [HW.full_eq]) HW.box_eq (fun _ _ ↦ by rw [HW.free_eq])

end RChoice

end CoreLean.WilsonLoop.Label
