module

public import CoreLean.WilsonLoop.Core.ChainBoxAtTermSmall
public import CoreLean.WilsonLoop.Core.OperationFieldAtTerm
public import CoreLean.WilsonLoop.Core.WilsonTailAtPair
public import CoreLean.WilsonLoop.Core.WilsonTailAtNewBackground

/-!
# The Wilson tail at the fields of a term — the tests of the operation

The hypotheses of `lem:wilson-tail` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) at the new
background use the bound of the plaquettes of `prop:history-regular`(ii) for the new label.  For
this the test function `χ_n(Ω'_n)` of the new label must not vanish at the new data, and the tests
of the operation must pass at the field `V_n` after it.  This file collects the conditions on `V_n`,
derives `χ_n(Ω'_n) ≠ 0` from them by `lem:box-tests`, and shows that the fields of the new term
satisfy them.

## Main definitions

* `Label.RChoice.IsTestedOperationField`: a field after the operation at which the tests of the
  operation and those of the components of the first class pass.
* `Label.RChoice.IsWilsonTailTerm`: the hypotheses of `lem:wilson-tail` hold at the new background,
  at the fields of a term, for given centres.
* `Label.RChoice.HasWilsonTailAtComponents`: in every treated component there is a centre at which
  the configurations have their values and the hypotheses hold, at a field `V_n` after the
  operation.

## Main statements

* `CoreTerm.labelTest_newData_ne_zero`: `χ_n(Ω'_n) ≠ 0` at the new data.
* `DensityTerm.ComponentForm.ROperationData.isTestedOperationField_smul`: the field `u • V_n` of the
  new term is a tested field after the operation, where the factors of its integrand do not vanish.
* `Label.RChoice.IsWilsonPartTerm.hasWilsonTailAtComponents`: `lem:wilson-part` gives the centres,
  so the hypotheses of `lem:wilson-tail` hold at them.

## References

* Core, `lem:wilson-tail`, `lem:component-hypotheses`(ii), `lem:box-tests`, `def:history`(iii),
  `eq:r-term`, `prop:history-regular`(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-! ### The tests at the field after the operation -/

/-- **A field after the operation at which its tests pass** (Core, the paragraph before
`eq:chain-box-field`, `def:history`(iii)(c), `eq:r-component`), for the data `V` of the label and
the numbers `c` of the densities: `V_n` is a field after the operation (`IsOperationField`), the
tests of the relic regions pass at it, and `χ_n(X^{∼-6})` does not vanish at it for the components
`X` of the first class.  The fields of the new term are such fields
(`DensityTerm.ComponentForm.ROperationData.isTestedOperationField_smul`). -/
structure Label.RChoice.IsTestedOperationField {ℓ : Label C n} (ρ : ℓ.RChoice)
    (c : DensityConstants C G) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (V : Data G C.toScales)
    (Vn : GField G (C.cellNum n)) : Prop
    extends ρ.IsOperationField (P := c.op n) 𝔫 R s V Vn where
  /-- The tests of the relic regions pass at `V_n`. -/
  operationTestsPass : c.historyNumbers.OperationTestsPass ρ Vn
  /-- `χ_n(X^{∼-6}) ≠ 0` at `V_n`, for `X` of the first class. -/
  componentTest_ne_zero : ∀ X ∈ ρ.first, ℓ.componentTest X c.historyTests Vn ≠ 0

variable {t : CoreTerm C G n} {c : DensityConstants C G}

/-- **The test function of the new label does not vanish at the new data** (Core, `lem:box-tests`,
`def:density`(iv)): let the integrand of a term `t` before the operation not vanish at `x`, let
`V_n` be `V''` off the boxes for the data of `t` at `x`, and let `χ_n(X^{∼-6})` not vanish at `V_n`
for the components of the first class.  Then `χ_n(Ω'_n) ≠ 0`, by the tests which `t` has: those of
its label (`CoreTerm.HasHistorySupport`) and those of `lem:box-tests` (`CoreTerm.HasBoxTests`). -/
theorem CoreTerm.labelTest_newData_ne_zero {κ : ℝ} {hr : G.IsLogRadius κ} {P : OperationParams}
    {ρ : t.label.RChoice} (hρ : ρ.TreatsSmallOld P) (ht : t.HasAveragedData hr)
    (hsupp : t.HasHistorySupport c) (hbox : t.HasBoxTests c P) {x : t.Field}
    (hx : t.integrand x ≠ 0) {Vn : GField G (C.cellNum n)}
    (hVn : t.label.EqOffTreatedBoxes P ρ.treated
      (t.label.chainOldData P ρ.treated hr (t.data x)) Vn)
    (hfirst : ∀ X ∈ ρ.first, t.label.componentTest X c.historyTests Vn ≠ 0)
    (hLR : 27 < C.L * C.R n) :
    c.historyTests.labelTest (t.label.rLabel ρ hLR) (ρ.newData (t.data x) Vn n) ≠ 0 := by
  refine c.historyTests.labelTest_rLabel_ne_zero (V' := t.toBlock x) hρ hLR (fun b hb ↦ ?_)
    (hsupp x hx).2 (fun X hX ↦ hbox x hx X (hρ X hX)) fun X hX ↦ ?_
  · by_cases hZ : b ∈ C.bondsMeeting n t.label.ord_le ρ.region
    · rw [Label.RChoice.newData_self_of_mem hZ, hVn b hZ hb, ht.chainOldData_eq hρ _ hZ]
    · rw [Label.RChoice.newData_self_of_notMem hZ, ht.data_self]
  · -- in a component of the first class the new data are `V_n`
    refine (Label.componentTest_congr X c.historyTests fun b hb ↦ ?_).trans_ne (hfirst X hX)
    exact Label.RChoice.newData_self_of_mem (Scales.bondsMeeting_mono
      (Label.RChoice.unionSites_subset_region ρ (ρ.first_subset hX))
        (Scales.bondsWithin_subset_bondsMeeting _ (Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb)))

/-- **The fields of the new term are tested fields after the operation** (Core, `eq:r-term`,
`lem:r-integrals`): at a field `y` of the new term and coordinates `β` of the integrals over the
first class at which the factors and the densities do not vanish, for the data of the old field and
the field `u • V_n`, where `u` is the transformation into the gauges of the boxes of the first
class. -/
theorem DensityTerm.ComponentForm.ROperationData.isTestedOperationField_smul
    {f : t.ComponentForm} {D : f.ROperationData (c.op n)} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {ρ : t.label.RChoice}
    {y : f.RSpace (c.op n) hL ρ} {β : D.RCoord ρ} (h𝔫 : 𝔫.toHistoryTests = c.historyTests)
    (hρ : ρ.TreatsSmallOld (c.op n).toOperationParams)
    (hD : ∀ X : ρ.first, (D.firstIntegral X.2).IsOverSlab)
    (ht : t.HasAveragedData 𝔫.cubeTest.hr) (hy : D.rFactor hL 𝔫 r c.boxSmallness y β ≠ 0)
    (hβ : D.density (D.rBlock y) β ≠ 0) :
    ρ.IsTestedOperationField c 𝔫 r c.boxSmallness (t.data (D.oldPoint y β))
      (ρ.firstBoxGauge (c.op n) r (D.rBlock y) • D.rBlock y) where
  toIsOperationField := isOperationField_smul hρ hD ht hy hβ
  operationTestsPass := (Label.RChoice.operationTestsPass_smul_firstBoxGauge hρ).2
    (operationTestsPass_rBlock h𝔫 rfl rfl hρ (relicIndicator_ne_zero_iff.1
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy)))))
  componentTest_ne_zero X hX := by
    rw [Label.componentTest_smul, ← h𝔫]
    exact prod_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy)))
      X hX

/-! ### The Wilson tail -/

namespace Label.RChoice

variable {ℓ : Label C n}

/-- **The hypotheses of `lem:wilson-tail` hold at the new background, at the fields of a term**
(Core, `lem:component-hypotheses`(ii)), for the data `V` of the label, the block field `Vt`, centres
`z` of the boxes, a transformation `v` into the gauge of the boxes and reference data `W₀`, as in
`RChoice.IsWilsonPartTerm`, the constant `B₃` of `thm:minimiser` and the numbers `c` of the
densities.

Let `V_n` be a field after the operation at which its tests pass, `X` a treated component, `U` a
continuation of `U_n`, and `𝒵` a centre of the body at the new background, at which the
configurations of `def:wilson-part` have their values (`HasNewBackgroundConfigs`); there is such a
centre by `lem:wilson-part` (`IsWilsonPartTerm`).  Then `AreSmallOld.IsWilsonTailAt` holds with
`b = 0` and `t = 2L²B₃a_⋆`, as in `IsChainRegularTerm.exists_isWilsonTailAt`.  The configuration
`c^{(0)}_X` is continued off its support `X ∩ W⁺` by the data of layer zero (`realLabelField`). -/
def IsWilsonTailTerm (c : DensityConstants C G) {ρ : ℓ.RChoice}
    (hρ : ρ.TreatsSmallOld (c.op n).toOperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Vt : GField G (C.cellNum n))
    (V : Data G C.toScales) (Kd : BackgroundFieldNumbers) (B₃ : ℝ) (v : Site C.size → G.carrier)
    (W₀ : Data G C.toScales) : Prop :=
  ∀ {Vn : GField G (C.cellNum n)}, ρ.IsTestedOperationField c 𝔫 R s V Vn →
  ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated),
  ∀ {U : GField G C.size}, restrict (ℓ.chainNewSupport ρ.treated) U =
    ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
      (ℓ.chainOldData (c.op n).toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn →
  ∀ {ε ε' : ℝ} {𝒵 : ℓ.BodyCentre (c.op n).toOperationParams G 𝔫.cubeTest.hG},
    IsNewBackgroundBodyCentre hρ hL 𝔫 R s z Kd ε ε'
      ((ℓ.chainOldData (c.op n).toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀
      (V.gauge v) (ρ.boxesBackground 𝔫 R s (c.op n) Vt) Vn U X 𝒵 →
  ∀ {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n (c.op n).toOperationParams G}
    {H₁ H₂ H₃ : Form1 N C.size}, HasNewBackgroundConfigs hρ hL 𝔫 R s V v Vn U X 𝒵 f H₁ H₂ H₃ →
  hρ.IsWilsonTailAt hL 𝔫.toBoundaryParams X (c.op n).aStar 0
    (2 * (C.L : ℝ) ^ 2 * B₃ * (c.op n).aStar) U
    ((ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V).gauge (ℓ.toDomainSeq.cellGauge v)) U
    ((hρ X hX).realLabelField hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0)
    ((ℓ.boxMinimiserAt (c.op n) X 𝔫 (R X) s Vn).extend 1)
    ((𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) Vn).extend 1)
    (Data.averages 𝔫.cubeTest.hr
      ((ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V).gauge (ℓ.toDomainSeq.cellGauge v)))
    ((hρ X hX).realLabelData hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0)
    (ℓ.boxBackgroundAt (c.op n) X 𝔫 (R X) s Vn)
    (hρ.bodyConfig hL 𝔫 R s X 𝒵 U.toConfig f H₁ H₂ H₃) (hρ.fullConfig hL 𝔫 X 𝒵 U.toConfig)
    (𝒵.boxConfig 𝔫 R s X U.toConfig) (𝒵.freeConfig 𝔫 X U.toConfig)

/-- **`lem:wilson-part` and the hypotheses of `lem:wilson-tail` at the new background, in one
statement** (Core, `lem:component-hypotheses`(ii)), for the data `V` of the label, the block field
`Vt`, centres `z` of the boxes, a transformation `v` into the gauge of the boxes, reference data
`W₀`, and a field `V_n` after the operation.

Let `X` be a treated component and `U` a continuation of the new background `U_n`.  Then there is a
centre `𝒵` of the body, formed at `U_n` (`IsNewBackgroundBodyCentre`), such that at the fields `f`
of the term in `X` and the forms of `prop:chain-real` (`IsNewBackgroundArguments`)

* the configurations of `def:wilson-part` have their values, and with them the Wilson part for all
  cutoffs (`HasNewBackgroundConfigs`, `HasNewBackgroundConfigs.wilsonPart_eq`);
* the hypotheses of `lem:wilson-tail` hold at the gauge field `U`, with `b = 0` and
  `t = 2L²B₃a_⋆` (`AreSmallOld.HasWilsonTailAt`).

The Core has `t = 2B₃a_⋆`.  The factor `L²` is that of `IsChainRegularTerm.exists_isWilsonTailAt`: a
corner of a plaquette can lie in the layer below that of its base point
(`AreSmallOld.WilsonTailRegular.isWilsonTailAt`). -/
def HasWilsonTailAtComponents {P : ROperationParams} {ρ : ℓ.RChoice}
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) (Vt : GField G (C.cellNum n))
    (V : Data G C.toScales) (Kd : BackgroundFieldNumbers) (Kc : CriticalExpansionNumbers)
    (B₃ ε₁ α₁ ε ε' : ℝ) (v : Site C.size → G.carrier) (W₀ : Data G C.toScales)
    (Vn : GField G (C.cellNum n)) : Prop :=
  ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated),
  ∀ {U : GField G C.size}, restrict (ℓ.chainNewSupport ρ.treated) U =
    ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
      (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn →
  ∃ 𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG,
    IsNewBackgroundBodyCentre hρ hL 𝔫 R s z Kd ε ε'
      ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
      (ρ.boxesBackground 𝔫 R s P Vt) Vn U X 𝒵 ∧
    ∀ {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
      {A : ℓ.ChainArguments N},
      (hρ X hX).FieldsAgree hL (f X)
        ((hρ X hX).newBackgroundFields hL 𝔫 (R X) s (z X) (V.gauge v) U) →
      ρ.IsNewBackgroundArguments 𝔫.toBoundaryParams hL hρ Kd Kc ε₁ α₁
        ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
        (ρ.boxesBackground 𝔫 R s P Vt) Vn U A →
      HasNewBackgroundConfigs hρ hL 𝔫 R s V v Vn U X 𝒵 f A.form₁ A.form₂ A.form₃ ∧
      hρ.HasWilsonTailAt hL 𝔫 R s X 𝒵 U f A.form₁ A.form₂ A.form₃ 0
        (2 * (C.L : ℝ) ^ 2 * B₃ * P.aStar)

/-- **`lem:wilson-part` gives the centres at which the hypotheses of `lem:wilson-tail` hold** (Core,
`lem:component-hypotheses`(ii)), at a field after the operation at which its tests pass. -/
theorem IsWilsonPartTerm.hasWilsonTailAtComponents {c : DensityConstants C G} {ρ : ℓ.RChoice}
    {hρ : ρ.TreatsSmallOld (c.op n).toOperationParams} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
    {V : Data G C.toScales} {φ : ℕ → Site C.size → ℝ} {Kd : BackgroundFieldNumbers}
    {Kc : CriticalExpansionNumbers} {B₃ ε₁ α₁ ε ε' : ℝ} {v : Site C.size → G.carrier}
    {W₀ : Data G C.toScales} (H : IsWilsonPartTerm hρ hL 𝔫 R s z Vt V φ Kd Kc ε₁ α₁ ε ε' v W₀)
    (H' : IsWilsonTailTerm c hρ hL 𝔫 R s z Vt V Kd B₃ v W₀) {Vn : GField G (C.cellNum n)}
    (hVn : ρ.IsTestedOperationField c 𝔫 R s V Vn) :
    HasWilsonTailAtComponents hρ hL 𝔫 R s z Vt V Kd Kc B₃ ε₁ α₁ ε ε' v W₀ Vn := by
  intro X hX U hU
  obtain ⟨𝒵, h𝒵, h⟩ := H hVn.toIsOperationField hX hU
  refine ⟨𝒵, h𝒵, fun hf hA ↦ ?_⟩
  obtain ⟨hcfg, -⟩ := h hf hA
  exact ⟨hcfg, _, _, _, _, _, _, _, _, H' hVn hX hU h𝒵 hcfg, hcfg.label_eq⟩

end Label.RChoice

end CoreLean.WilsonLoop
