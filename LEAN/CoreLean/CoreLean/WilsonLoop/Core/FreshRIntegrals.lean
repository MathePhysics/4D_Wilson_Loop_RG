module

public import CoreLean.WilsonLoop.Core.BoxDensityBound
public import CoreLean.WilsonLoop.Core.BoxFieldLocality
public import CoreLean.WilsonLoop.Core.FreeMinimiserContinuity
public import CoreLean.WilsonLoop.Core.RDecomposition
public import CoreLean.WilsonLoop.Core.RIntegratedMean
public import CoreLean.WilsonLoop.Core.StepBoxTests
public import CoreLean.WilsonLoop.Core.TreatedBoxRegion

/-!
# The hypotheses of `lem:r-integrals` for the terms of a fresh density

`lem:r-integrals` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) asks of a term `τ_t` and
a small and old component `X` that "`𝒩^r_X > 0` wherever `Π_X` does not vanish", and its proof
uses the hypotheses of `lem:r-decomposition` and that the term is a finite measure
(`CoreTerm.IsRIntegralsSetting`).  For the terms of a fresh density these come from the hypotheses
of the operation with the first class integrated out (`CoreTerm.IsIntegratedOutSetting`), the
invariance under the groups of the stages (`lem:stage-invariance`(ii)) and `prop:box-denominator`:

* where the integrand and `Π_X` do not vanish, the tests of `prop:box-denominator` do not vanish at
  the block field (`CoreTerm.isBoxTested_toBlock`): `Π_X` contains `χ_{n,Λ}` at the field of the
  last stage, which is the block field off the box (`CoreTerm.HasStageField`), and the tests of a
  fresh density contain those of `X \ W_{n-1}^{∼4}` (`lem:box-tests`);
* so `prop:box-denominator`, at the fields at which these tests do not vanish, gives the hypothesis
  of `lem:r-integrals` (`CoreTerm.IsIntegratedOutSetting.boxNormalisersNeZero`);
* in the setting of `thm:minimiser` the configuration `U^r_0 = U_{n,X}(V^r_Λ)` of a box is a Borel
  function of the field where its background is (`Label.IsBoxWeightMeasurable.isBoxMeasurable`),
  since the minimiser `U_{n,X}` is (`DomainSeq.MinimiserUniquenessHyp.measurable_freeMinimiser`);
  with `thm:minimiser` this gives the hypotheses of `lem:r-decomposition`.

## Main statements

* `Label.IsBoxWeightMeasurable.isBoxMeasurable`: the factors of the box are Borel functions of the
  data where its weight is, in the setting of `thm:minimiser` (ledger #629).
* `Label.IsSmallOld.isBoxTested_of_regionTest`: the tests of `prop:box-denominator` from `χ_{n,Λ}`
  at a field which agrees off the box and the tests of `X \ W_{n-1}^{∼4}`.
* `CoreTerm.isBoxTested_toBlock`: they do not vanish at the block field of a term of a fresh density
  where the integrand and `Π_X` do not.
* `CoreTerm.IsIntegratedOutSetting.isRIntegralsSetting`,
  `Density.IsIntegratedOutSetting.isRIntegralsSetting`: the hypotheses of `lem:r-integrals` for the
  terms of a fresh density.

## References

* Core `lem:r-integrals`, `lem:r-decomposition`, `prop:box-denominator`, `prop:box-background`,
  `lem:box-tests`, `lem:stage-invariance`, `def:box-background`, `thm:minimiser`.
-/

@[expose] public section

open Finset MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}

/-! ### The measurability of the configurations of the box -/

namespace Label

variable {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ}

/-- **The configuration `U^r_0 = U_{n,X}(V^r_Λ)` of the box is a Borel function of the field where
the weight of the box is** (Core `def:box-background`(iii), implicit; ledger #629): in the setting
of `thm:minimiser` for the numbers `𝔫` of the stages (`HistoryTests.MinimiserSetting`), if `V^r_Λ`
and its domain are Borel (`IsBoxWeightMeasurable`), so are `U^r_0` and the set where it is defined
(`IsBoxMeasurable`): the minimiser `U_{n,X}` is a Borel function of the data
(`DomainSeq.MinimiserUniquenessHyp.measurable_freeMinimiser`), and the set where it is defined is
closed (`CubeTestParams.isClosed_setOf_isFreeDefined`). -/
theorem IsBoxWeightMeasurable.isBoxMeasurable [NeZero N] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc)
    (h : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) : ℓ.IsBoxMeasurable P X 𝔫 R s :=
  have H := (hS.minimiserHyp_freeSeq ℓ.ord_le
    ((C.pi n ℓ.ord_le).isUnion_unionSites X)).toMinimiserUniquenessHyp
  { h.toIsFreeMinimiserContinuous with
    boxMinimiserMeasurable :=
      { measurableSet_isBoxDefined := h.measurableSet_hasBoxBackground.inter
          ((𝔫.cubeTest.isClosed_setOf_isFreeDefined 𝔫.𝔱 H).measurableSet.preimage
            h.measurable_boxBackground)
        measurable_boxMinimiser := (H.measurable_freeMinimiser 𝔫.𝔱).comp
          h.measurable_boxBackground } }

/-- **The tests of `prop:box-denominator` do not vanish at a field `V`** (Core, `lem:box-tests`,
`prop:box-background`) for a small and old component `X`, if `χ_{n,Λ}` does not vanish at a field
`V₁` which agrees with `V` on the bonds in `X` with no end in `Λ_X`, and the test function of the
cubes of `𝗌_n` in `X \ W_{n-1}^{∼4}` does not vanish at `V`. -/
theorem IsSmallOld.isBoxTested_of_regionTest (hX : ℓ.IsSmallOld P.toOperationParams X)
    {V V₁ : GField G (C.cellNum n)}
    (h₁ : ∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
      b ∉ ℓ.treatedBoxBonds P X → V₁ b.1 b.2 = V b.1 b.2)
    (hbox : ℓ.boxTestFactorAt P X 𝔫 V₁ ≠ 0)
    (htest : 𝔫.toHistoryTests.regionTest n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X \ ℓ.oldNbhd X (n - 1) 4) V ≠ 0) :
    ℓ.IsBoxTested P X 𝔫 V where
  boxTestFactorAt_ne_zero := boxTestFactorAt_congr_of_notMem (𝔫 := 𝔫) hX h₁ ▸ hbox
  testProduct_ne_zero := by
    rw [← 𝔫.toHistoryTests.regionTest_of_ne_zero (Nat.ne_zero_of_lt hX.oldOrder_lt)]
    exact 𝔫.toHistoryTests.regionTest_ne_zero_of_inner_subset
      (inner_mono hX.inter_enlargeIter_Ω_subset) (fun _ _ ↦ .refl _ _) htest

end Label

/-! ### The tests of `prop:box-denominator` at the fields of a term -/

namespace CoreTerm

variable [NeZero N] {t : CoreTerm C G n} {P : ROperationParams} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {X : Finset (C.pi n t.label.ord_le).Idx} {R : SignedPerm (Fin 4)}
  {s : ℝ} {c : DensityConstants C G}

/-- **The tests of `prop:box-denominator` do not vanish at the block field of a term of a fresh
density where the integrand and `Π_X` do not** (Core, `lem:box-tests`, `prop:box-background`; the
paragraph before `lem:r-integrals`, "`𝒩^r_X > 0` wherever `Π_X` does not vanish"), for a small and
old component `X`: `Π_X` contains `χ_{n,Λ}` at the field of the last stage
(`boxTestFactorAt_ne_zero_of_operationTestFactor_ne_zero`), which is the block field on the bonds in
`X` with no end in `Λ_X` (`HasStageField`), and the tests of a fresh density contain those of
`X \ W_{n-1}^{∼4}` (`HistoryTests.regionTest_sdiff_oldNbhd_ne_zero`). -/
theorem isBoxTested_toBlock (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (ht : t.HasStageField P 𝔫)
    (hO : ∀ x, t.integrand x ≠ 0 → t.freshTest c P.toOperationParams x ≠ 0)
    (hX : t.label.IsSmallOld P.toOperationParams X) {x : t.Field} (hx : t.integrand x ≠ 0)
    (hT : t.operationTestFactor P hL 𝔫 X R s x ≠ 0) :
    t.label.IsBoxTested P X 𝔫 (t.toBlock x) := by
  have htest := hO x hx
  refine hX.isBoxTested_of_regionTest (ht x hx X hX)
    (boxTestFactorAt_ne_zero_of_operationTestFactor_ne_zero hT) ?_
  rw [h𝔫]
  exact c.historyTests.regionTest_sdiff_oldNbhd_ne_zero hX (left_ne_zero_of_mul htest)
    (right_ne_zero_of_mul htest)

/-! ### The hypotheses of `lem:r-integrals` -/

variable {S : Finset (Finset (C.pi n t.label.ord_le).Idx)}
  {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)}

/-- **`prop:box-denominator` gives the hypothesis of `lem:r-integrals` on a term of a fresh
density** (Core, the paragraph before `lem:r-integrals`: "`𝒩^r_X > 0` wherever `Π_X` does not
vanish"; `BoxNormalisersNeZero`), if `𝒩^{r_X}_X ≠ 0` at every field at which the tests of the
proposition do not vanish: these tests do not vanish at the block field where the integrand and
`Π_X` do not (`isBoxTested_toBlock`). -/
theorem IsIntegratedOutSetting.boxNormalisersNeZero (h : t.IsIntegratedOutSetting P S 𝔫 r s c)
    (hN : ∀ X ∈ S, t.label.IsSmallOld P.toOperationParams X → ∀ V,
      t.label.IsBoxTested P X 𝔫 V → t.label.boxNormaliser P X 𝔫 (r X) s V ≠ 0) :
    t.BoxNormalisersNeZero P hL 𝔫 r s S := fun X hXS hX ↦
  Filter.Eventually.of_forall fun _ hx hT ↦ hN X hXS hX _
    (isBoxTested_toBlock h.toHistoryTests_eq h.hasStageField h.freshTest_ne_zero hX hx hT)

/-- **The hypotheses of `lem:r-integrals` on a term of a fresh density** (Core, `lem:r-integrals`,
`lem:r-decomposition`; `IsRIntegralsSetting`), at the number `B₃` of `thm:minimiser`, in the setting
of the theorem for the numbers of the stages: the hypotheses of the operation with the first class
integrated out (`IsIntegratedOutSetting`), the invariance under the groups of the stages
(`lem:stage-invariance`(ii)) and `𝒩^{r_X}_X ≠ 0` at the fields of `prop:box-denominator`.  The
factors of the boxes are then Borel (`Label.IsBoxWeightMeasurable.isBoxMeasurable`), which with
`thm:minimiser` gives the hypotheses of `lem:r-decomposition`
(`HistoryTests.MinimiserSetting.isRDecompositionSetting`). -/
theorem IsIntegratedOutSetting.isRIntegralsSetting (h : t.IsIntegratedOutSetting P S 𝔫 r s c)
    {r₀ : ℝ} {L : ℕ} {K : MinimiserConstants G r₀ L} {hr : G.IsLogRadius r₀} {hG : G.LieInput}
    {eMc : ℕ} (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc)
    (hinv : t.IsStagesGaugeInvariant P S)
    (hN : ∀ X ∈ S, t.label.IsSmallOld P.toOperationParams X → ∀ V,
      t.label.IsBoxTested P X 𝔫 V → t.label.boxNormaliser P X 𝔫 (r X) s V ≠ 0) :
    t.IsRIntegralsSetting P S hL 𝔫 r s K.B₃ where
  rDecompositionSetting := hS.isRDecompositionSetting hL fun X hXS hX ↦
    (h.isBoxWeightMeasurable X hXS hX).isBoxMeasurable hS
  isStagesGaugeInvariant := hinv
  isBoxWeightMeasurable := h.isBoxWeightMeasurable
  integrable := h.integrable
  boxNormalisersNeZero := h.boxNormalisersNeZero hN

end CoreTerm

namespace Density

variable [NeZero N] {ϱ : Density C G n} {P : ROperationParams} {S : ϱ.ComponentSets}
  {𝔫 : StageNumbers C G} {s : ℝ} {c : DensityConstants C G}

/-- **The hypotheses of `lem:r-integrals` on the terms of a fresh density** (Core,
`lem:r-integrals`, `lem:r-decomposition`; `Density.IsRIntegralsSetting`), at every choice of the
orientations, in the setting of `thm:minimiser` for the numbers of the stages: the hypotheses of the
operation with the first class integrated out, the invariance of the terms under the groups of the
stages, and `𝒩^r_X ≠ 0` at the fields of `prop:box-denominator` for every isometry `r`
(`CoreTerm.IsIntegratedOutSetting.isRIntegralsSetting`). -/
theorem IsIntegratedOutSetting.isRIntegralsSetting (h : ϱ.IsIntegratedOutSetting P S 𝔫 s c)
    (hL : 28 ≤ C.L) {r₀ : ℝ} {L : ℕ} {K : MinimiserConstants G r₀ L} {hr : G.IsLogRadius r₀}
    {hG : G.LieInput} {eMc : ℕ} (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc)
    (hinv : ∀ i, (ϱ.term i).IsStagesGaugeInvariant P (S i))
    (hN : ∀ i, ∀ X ∈ S i, (ϱ.term i).label.IsSmallOld P.toOperationParams X → ∀ V,
      (ϱ.term i).label.IsBoxTested P X 𝔫 V → ∀ R : SignedPerm (Fin 4),
        (ϱ.term i).label.boxNormaliser P X 𝔫 R s V ≠ 0) :
    ϱ.IsRIntegralsSetting P S hL 𝔫 s := fun i ↦
  ⟨K.B₃, fun r ↦ (h i r).isRIntegralsSetting hS (hinv i) fun X hXS hX V hV ↦
    hN i X hXS hX V hV _⟩

end Density

end WilsonLoop

end CoreLean
