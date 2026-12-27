module

public import CoreLean.WilsonLoop.Core.ChainOperationField
public import CoreLean.WilsonLoop.Core.ChainRealThird

/-!
# The hypotheses of the chain at a term

`prop:chain-regular` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) gives, at the fields of
a term on which an operation acts, a transformation `v` into the gauge of the boxes and the sources
of the bounds of the chain (`Label.RChoice.IsChainRegularTerm`).  The statements on the chain ask
for them in other forms: (H1)-(H3) in the gauge of the boxes, the hypotheses of the third link, and
those of `lem:label-data-background` in every treated component.  This file has these forms, for the
theorems which apply the chain at a term.

## Main statements

All are in the namespace `CoreLean.WilsonLoop.Label.RChoice.IsChainRegularTerm`.

* `chainHyp`: (H1)-(H3) at the data `V''^v`, for every field after the operation.
* `chainNewMember_gauge`: the new background is the same for `V''^v` and for `V''`.
* `backgroundField_gauge`: the background of the label in the gauge of the boxes.
* `thirdLinkHyp`: the hypotheses of the third link, with the trivial bound `2` of (H3).
* `stageData_gauge_eq`, `field_eq_stageData`: `v` does not change the data `V^{(N)}` of a component
  on its bonds with no end in the box, which are those of the block field there.
* `newField_eq_field`: a field after the operation is the block field there.
* `labelDataHyp_field`, `exists_labelDataHyp`: the hypotheses of `lem:label-data-background` at the
  block field of the term, and at a continuation of the new background.

## References

* Core, `prop:chain-regular`, `prop:chain-real`, `lem:third-link-identity`,
  `lem:label-data-background`, `def:box-fluctuation`(iv), `def:successive-sequences`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.RChoice.IsChainRegularTerm

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝔫 : StageNumbers C G}
  {hL : 28 ≤ C.L} {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
  {K' : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers} {ε₁ α₀ a : ℝ}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s B₃ ϑ εp εb α : ℝ}
  {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt Vn : GField G (C.cellNum n)}
  {V W₀ : Data G C.toScales} {v : Site C.size → G.carrier}
  {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)}
  (H : IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ εp εb α a z Vt V K' Kd ε₁ α₀ Θ v W₀)
include H

/-- **(H1)-(H3) at the fields of a term in the gauge of the boxes** (Core, `prop:chain-regular`,
`prop:chain-real`), for every field `V_n` after the operation. -/
theorem chainHyp {Kc : CriticalExpansionNumbers} {α₁ : ℝ}
    (hK : Kc.IsSmall C.L (C.L ^ 𝔫.cubeTest.eMc) K'.M₁ α₀ α₁)
    (hVn : ρ.IsOperationField (P := P) 𝔫 R s V Vn) :
    ρ.ChainHyp 𝔫.toBoundaryParams hL hρ K' Kd Kc ε₁ α₀ α₁
      ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀
      (ρ.boxesBackground 𝔫 R s P Vt) Vn := by
  have Hinv := H.chainInvariantHyp Vn hVn
  rw [← (show 𝔫.toBoundaryParams.M₁ = K'.M₁ from Hinv.isOfMinimiser.M₁_eq)] at hK
  exact ⟨Hinv.gauge v H.isGaugeOfBoxes.eq_one_of_notMem, H.chainCutHyp, hK⟩

/-- **The new background does not see the gauge of the boxes** (Core, `def:box-fluctuation`(iv),
`def:chain-members`(iii)): the transformation `v` is `1` off the boxes. -/
theorem chainNewMember_gauge :
    ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
        ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) Vn =
      ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
        (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn :=
  RChoice.chainNewMember_gauge 𝔫.toBoundaryParams hL hρ (fun x hx ↦
    H.isGaugeOfBoxes.eq_one_of_notMem x fun hx' ↦
      hx (hρ.treatedBoxRegion_subset_treatedRegion hx')) _ Vn

/-- **`thm:minimiser` at the label of the term** (Core, `prop:chain-regular`, (H1)): it holds for
the sequence of the label on `W⁺`, at the numbers of the tests. -/
theorem minimiserUniquenessHyp (hK' : K'.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG)
    (hVn : ρ.IsOperationField (P := P) 𝔫 R s V Vn) :
    ℓ.toDomainSeq.MinimiserUniquenessHyp 𝔫.cubeTest.hr ℓ.supportPlus 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v
      𝔫.cubeTest.a₁v K'.B₃ := by
  have h𝔟 := (H.chainInvariantHyp Vn hVn).isOfMinimiser
  obtain ⟨W, hW⟩ := h𝔟.exists_support_toDomainSeq_eq_supportPlus ℓ
  exact (hW ▸ h𝔟.minimiserHyp hK' 𝔫.toBoundaryParams.eMc_le_eM _ W).toMinimiserUniquenessHyp

/-- **The background of the label in the gauge of the boxes** (Core, `def:box-fluctuation`(iv)): the
background `U^{(0)}_n` at the data `V^v` is the transform of that at `V` by `v` at the centres of
the blocks. -/
theorem backgroundField_gauge (hK' : K'.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG)
    (hVn : ρ.IsOperationField (P := P) 𝔫 R s V Vn) (ha : a ≤ 𝔫.cubeTest.a₁v) :
    ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 (V.gauge v) =
      (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V).gauge (ℓ.toDomainSeq.cellGauge v) :=
  Label.backgroundField_gauge (H.minimiserUniquenessHyp hK' hVn) (H.isRegularData.mono ha) v

/-- **The hypotheses of the third link at a term** (Core, `lem:third-link-identity`), with the
trivial bound `2` in place of `α₁`, which holds for all data (`thirdLinkHyp_chainOldData`): the data
are regular with a constant `0 ≤ a ≤ ε₁ ≤ a^v_1` with `B₃a ≤ α₀`. -/
theorem thirdLinkHyp {eMc : ℕ} (hS : 𝔫.MinimiserSetting K' 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc)
    (hn : n ≠ 0) (ha : 0 ≤ a) (haε : a ≤ ε₁) (hε₁ : ε₁ ≤ 𝔫.cubeTest.a₁v) (haα : K'.B₃ * a ≤ α₀) :
    ThirdLinkHyp hρ 𝔫.toBoundaryParams hL ε₁ α₀ 2
      (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) W₀ V :=
  thirdLinkHyp_chainOldData hρ hL hS hn ha (haε.trans hε₁) haε haα H.isRegularData
    fun i _ b _ _ ↦ by
      refine (norm_sub_le _ _).trans ?_
      rw [CStarRing.norm_of_mem_unitary (G.unitary _ (Subtype.prop _)), norm_one]
      norm_num

/-- The transformation into the gauge of the boxes does not change the data `V^{(N)}` of a treated
component on its bonds with no end in the box: `v = 1` off the boxes. -/
theorem stageData_gauge_eq {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated)
    {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X)) :
    ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) P.depth n b.1 b.2 =
      ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2 := by
  rw [stageData_gauge, Data.gauge_apply_of_notMem_bondsMeeting H.isGaugeOfBoxes.eq_one_of_notMem _
    (AreSmallOld.notMem_bondsMeeting_treatedBoxRegion hρ hX hb)]

/-- In the gauge of the boxes, `Vt` is the data `V^{(N)}` of a treated component on its bonds with
no end in the box: `v = 1` off the boxes. -/
theorem field_eq_stageData {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated)
    {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X)) :
    Vt b.1 b.2 = ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2 := by
  rw [H.isInGaugeOfBoxes.field_eq X hX b hb, chainOldData_gauge,
    Data.gauge_apply_of_notMem_bondsMeeting H.isGaugeOfBoxes.eq_one_of_notMem _
      (AreSmallOld.notMem_bondsMeeting_treatedBoxRegion hρ hX hb)]
  exact AreSmallOld.chainOldData_of_mem_bondsMeeting hρ hX ℓ.ord_le
    (Scales.bondsWithin_subset_bondsMeeting _ (Scales.mem_outerBonds.1 hb).1)

/-- **A field `V_n` after the operation is `Vt` off the box** (Core, the paragraph before
`eq:chain-box-field`), on the bonds in a treated component with no end in the box: both are the data
`V''` there. -/
theorem newField_eq_field (hVn : ρ.IsOperationField (P := P) 𝔫 R s V Vn)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X)) : Vn b.1 b.2 = Vt b.1 b.2 := by
  rw [H.field_eq_stageData hX hb]
  have hbX := Scales.bondsWithin_subset_bondsMeeting _ (Scales.mem_outerBonds.1 hb).1
  exact (hVn.eqOffTreatedBoxes b
    (Scales.bondsMeeting_mono (unionSites_subset_treatedRegion hX) hbX)
    (AreSmallOld.notMem_bondsMeeting_treatedBoxRegion hρ hX hb)).trans
      (AreSmallOld.chainOldData_of_mem_bondsMeeting hρ hX ℓ.ord_le hbX)

/-- **The hypotheses of `lem:label-data-background` at the block field of the term** (Core,
`def:box-fluctuation`(iv)), for the data of the label in the gauge of the boxes. -/
theorem labelDataHyp_field {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) :
    (hρ X hX).LabelDataHyp hL 𝔫 (R X) s (V.gauge v) (V.gauge v) (Θ X)
      (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) Vt.toConfig) :=
  H.isGaugeOfBoxes.labelDataHyp X hX _
    (fun _ hb ↦ congrArg ((↑) : G.carrier → GLN) (H.field_eq_stageData hX hb)) V
      fun _ _ _ _ _ ↦ rfl

end

/-- **The hypotheses of `lem:label-data-background` at a continuation of the new background** (Core,
the proof of `prop:chain-real`): there is `c > 0`, depending on `G`, `r_G` and `L`, with the
following property.  Let `prop:chain-regular` hold at the fields of a term, with `B₃a^v_1 ≤ c`, let
`V_n` be a field after the operation, `U` a continuation of the new background `U_n` and `X` a
treated component.  Then the averages of the order `n` of `U` are the data `V^{(N)}` of `V^v` on the
bonds in `X` with no end in the box, and the hypotheses of the lemma hold for `V^v` and `F^v`, with
the reference data of the box at `U`, for every field `F` which is `V` next to `W_h`. -/
theorem exists_labelDataHyp {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L}
      {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
      {Kc : CriticalExpansionNumbers} {ε₁ α₀ α₁ a : ℝ}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s B₃ ϑ εp εb α : ℝ}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
      {V W₀ : Data G C.toScales} {v : Site C.size → G.carrier}
      {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)},
      IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ εp εb α a z Vt V K' Kd ε₁ α₀ Θ v W₀ →
      K'.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG → K'.B₃ * K'.a₁v ≤ c →
      Kc.IsSmall C.L (C.L ^ 𝔫.cubeTest.eMc) K'.M₁ α₀ α₁ →
      ∀ {Vn : GField G (C.cellNum n)}, ρ.IsOperationField (P := P) 𝔫 R s V Vn →
      ∀ {U : GField G C.size}, restrict (ℓ.chainNewSupport ρ.treated) U =
        ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
          (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn →
      ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated),
      (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X), C.complexAverages U.toConfig n b.1 b.2 =
          ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (V.gauge v) P.depth n b.1 b.2) ∧
      ∀ {F : Data G C.toScales}, (∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → F i b.1 b.2 = V i b.1 b.2) →
      (hρ X hX).LabelDataHyp hL 𝔫 (R X) s (V.gauge v) (F.gauge v) (Θ X)
        (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages U.toConfig n)) := by
  obtain ⟨c, hc, Havg⟩ := ChainHyp.exists_complexAverages_eq_stageData hr L
  refine ⟨c, hc, ?_⟩
  intro C hCL n ℓ P 𝔫 h𝔫 hL ρ hρ K' Kd Kc ε₁ α₀ α₁ a R s B₃ ϑ εp εb α z Vt V W₀ v Θ H hK' hKc hK Vn
    hVn U hU X hX
  have Hc := H.chainHyp hK hVn
  have havg := Havg hCL h𝔫 Hc hK' ((mul_le_mul_of_nonneg_left
    (Hc.ε₁_le_a₁v.trans_eq Hc.isOfMinimiser.a₁v_eq) K'.B₃_nonneg).trans hKc)
    (hU.trans H.chainNewMember_gauge.symm) hX (V₀ := V.gauge v) fun b hb ↦ by
      rw [← chainOldData_gauge]
      exact (AreSmallOld.chainOldData_of_mem_bondsMeeting hρ hX ℓ.ord_le
        (Scales.bondsWithin_subset_bondsMeeting _ (Scales.mem_outerBonds.1 hb).1)).symm
  exact ⟨havg, fun {F} hF ↦ H.isGaugeOfBoxes.labelDataHyp X hX _ (fun b hb ↦
    (havg b hb).trans (congrArg ((↑) : G.carrier → GLN) (H.stageData_gauge_eq hX hb))) F hF⟩

end CoreLean.WilsonLoop.Label.RChoice.IsChainRegularTerm
