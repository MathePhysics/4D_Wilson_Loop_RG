module

public import CoreLean.WilsonLoop.Core.BoxWeightSupport
public import CoreLean.WilsonLoop.Core.NormalisedWeight
public import CoreLean.WilsonLoop.Core.BoxLastTest
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiDiracOn
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.UniformAverage
public import CoreLean.WilsonLoop.Lattice.GaugeHaar
public import CoreLean.WilsonLoop.Lattice.Resample
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes
public import Mathlib.Probability.Kernel.WithDensity

/-!
# The weight of the box and the operation `𝐑'_X` on a measure

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:normalised-weight`)
integrates out, in a small and old component `X`, the field `V_n` on the bonds with an end in the
box `Λ_X`, and distributes it anew with a weight formed with the action alone.  This file defines
that weight, the measures `ν^r_X` and `ν̄^r_X` (`def:box-weight`), the operations `𝐑'_X` and `𝐑̄'_X`
on measures at the orientation `r` (`eq:r-prime`), and proves their normalisation
(`lem:r-normalisation`).

## The definitions of the Core (`def:box-weight`)

Let `X` be small and old, and `V_n` a field on the bonds of `T^{(n)}` in `X`.
* (i) With `V' = V_n (V^r_Λ)⁻¹` on the bonds `b` with an end in `Λ_X`,
  `w^r_X(V_n) = ∏_b χ̄(‖(1/i) log V'(b)‖/(M₀ ε_n)) exp(-A(ζ_X, U_{n,X}(V_n))/g_n²)`, and `0` where
  the logarithm or the configuration is not defined.
* (ii) `ν^r_X` is the probability measure on the fields on the bonds with an end in `Λ_X`, carried
  by the fields equal to `id` on `G_r`, with the density `w^r_X/𝒩^r_X` with respect to the Haar
  measure of the other bonds, `𝒩^r_X` the integral of `w^r_X`; it depends on the field `V^out_n` on
  the bonds of `X` with no end in `Λ_X`.
* (iii) At fixed `r`, `ν_X = ν^r_X`, and `ν̄_X = ν̄^r_X` is the image of `ν_X ⊗ Haar(u)` under
  `(V_n, u) ↦ V_n^u`, `u` the gauge transformations of the points of `T^{(n)}` in `Λ_X`.
* (iv) `𝐑'_X τ = ν_X(·; V^out_n) ⊗ τ^out`, `𝐑̄'_X τ = ν̄_X(·; V^out_n) ⊗ τ^out`.

The orientation `r` of a component is chosen once and used in all its factors, and the operation
is averaged over the `384` orientations afterwards (`def:r-operation`, `eq:joint-operation`,
`Density.rOperationMean`; the Core as restructured upstream on 17 Dec 2026, whose earlier (iii)
had the mean `ν_X = (1/384) ∑_r ν^r_X`).  So every object here is at a fixed orientation `R`.

## Main definitions

* `CoreLean.WilsonLoop.Label.treatedBoxBonds`, `Label.boxGaugeTreeAt`, `Label.boxBackgroundAt`:
  the bonds with an end in `Λ_X`, `G_r` and `V^r_Λ`.
* `CoreLean.WilsonLoop.Label.boxWeight`: `w^r_X`; `Label.boxWeightCutoffOn`: its cut-off factor, `0`
  where the weight is not defined.
* `CoreLean.WilsonLoop.Label.boxHaar`: the Haar measure of the fields on the bonds with an end in
  `Λ_X` which equal `1` on `G_r`; `Label.boxWeightedHaar`: the measure `w^r_X · boxHaar`.
* `CoreLean.WilsonLoop.Label.boxNormaliser`, `Label.boxMeasureAt`: `𝒩^r_X` and `ν^r_X`.
* `CoreLean.WilsonLoop.Label.boxGaugeHaar`, `Label.boxMeasureGaugeAt`: the Haar measure of the
  gauge transformations of the points in `Λ_X`, and `ν̄^r_X`.
* `CoreLean.WilsonLoop.Label.rPrimeAt`, `Label.rPrimeGaugeAt`: `𝐑'_X` and `𝐑̄'_X` at the orientation
  `r`.
* `CoreLean.WilsonLoop.Label.IsBoxWeightMeasurable`: the hypotheses of the measurability of `w^r_X`,
  `ν^r_X` and `ν̄^r_X` in the outer field (`U_{n,X}` continuous where defined, `V^r_Λ` and the set
  where it is defined Borel), with
  `Label.boxMeasureAtKernel` and `Label.boxMeasureGaugeAtKernel`, `ν^r_X` and `ν̄^r_X` as kernels,
  and `Label.boxWeightedHaarKernel`, `w^r_X · boxHaar` as a kernel (`Kernel.withDensity`).

## Main statements

* `Label.isProbabilityMeasure_boxMeasureAt`, `Label.isProbabilityMeasure_boxMeasureGaugeAt`:
  `lem:r-normalisation`(i); its positivity of `𝐑'_X τ` and `𝐑̄'_X τ` holds by construction, these
  being measures.
* `Label.boxNormaliser_eq_lintegral`, `Label.boxNormaliser_ne_top`, `Label.toReal_boxNormaliser`:
  `𝒩^r_X`, the mass of `w^r_X · boxHaar`, is the finite integral of `w^r_X`.
* `Label.boxMeasureAt_glue`, `Label.rPrimeAt_congr_outer`, `Label.rPrimeGaugeAt_congr_outer`:
  `ν^r_X` reads the outer field only off the bonds with an end in `Λ_X`, so that `𝐑'_X τ` and
  `𝐑̄'_X τ` depend on `τ^out` only (`eq:r-prime`).
* The instances `SFinite` and `IsFiniteMeasure` of `𝐑'_X τ` and `𝐑̄'_X τ`, without hypotheses on the
  measurability of `ν^r_X` (`GField.sFinite_resample`).
* `Label.integral_rPrimeAt`, `Label.rPrimeAt_apply_univ`: `lem:r-normalisation`(ii), where
  `𝒩^r_X ≠ 0` at the orientation `r` (the Core's lemma asks it for every `r`).
* `Label.integral_rPrimeGaugeAt`: `lem:r-normalisation`(iii).
* `Label.measurable_boxWeightAction`, `Label.measurable_boxWeight_comp` give measurability from
  a Borel minimiser and a background measurable along a family of fields.
* `Label.measurable_boxWeight`, `Label.measurable_boxWeightedHaar`, `Label.measurable_boxMeasureAt`,
  `Label.measurable_boxMeasureGaugeAt`: the weight is a Borel function of
  the field, and the measures are measurable in the outer field, under the named measurability
  hypotheses.

## Implementation notes

* **The fields.**  The measures `τ` are measures on the whole field `V_n` of `T^{(n)}`; the Core's
  `τ^out`, the image under the restriction to the bonds with no end in `Λ_X`, enters through the
  gluing (`GField.resample`): `𝐑'_X τ` draws `V` from `τ`, then the values on the bonds of `Λ_X`
  from `ν_X(·; V)`, and glues.  The measures `ν^r_X(·; V)` read `V` only off these bonds, through
  the field glued from the integration variable and `V`.
* **Pointwise measures.**  `ν^r_X` and `ν̄^r_X` are measures for each outer field, defined
  without hypotheses: `ν^r_X = (𝒩^r_X)⁻¹ • w^r_X · Haar`, which is a probability measure where
  `𝒩^r_X > 0` and `0` where `𝒩^r_X = 0` (`w^r_X ≤ 1`, so `𝒩^r_X ≤ 1`).  They are measurable in the
  outer field, hence kernels, under the hypotheses of the measurability of `U_{n,X}` and of
  `V^r_Λ` (`Label.IsBoxWeightMeasurable`): the
  statements which integrate against `𝐑'_X τ` take them, as the measurability of the factors of
  the operation does (`Label.IsBoxMeasurable`).  `𝐑'_X τ` is the junk value `0` if `ν^r_X` is not
  measurable (`GField.resample`).
* **The zero convention.**  `w^r_X = 0` where `V^r_Λ` is not defined
  (`CubeTestParams.HasBoxBackground`), where `‖V'(b) - 1‖ ≥ 1` for a bond `b` (the series of the
  logarithm, `bondLog`, does not converge) or where `U_{n,X}(V_n)` is not defined
  (`IsFreeDefined`).  The Core's logarithm (`def:logarithm`) is defined except where `V'(b)` has
  an eigenvalue in `(-∞, 0]`; for unitary `V'(b)` with `‖V'(b) - 1‖ ≥ 1`,
  `‖(1/i) log V'(b)‖ ≥ π/3`, so the two conventions give the same weight when
  `(1 + κ_s) M₀ ε_n ≤ π/3`, as in the Core's regime.  The Core defines `w^r_X` only where
  `χ_{n,Λ}` does not vanish.  There the existence of `V^r_Λ` is given by `prop:box-background`
  only under its further hypotheses (`χ_n ≠ 0` on `X ∩ Ω_n^{∼4}`, `ε_n` small), and where `V^r_Λ`
  is missing the Core's clause on the logarithm gives `w^r_X = 0`, as here.  The domain of `V^r_Λ`
  here contains the Core's (ledger #703); the two coincide once the converse inclusion is proved,
  and until then the weight and `φ_Λ` may be nonzero where the Core's are `0` (ledger #704).
* **The parameters.**  The isometry `r` is a signed permutation `R` of the axes, of which there are
  `384 = 2⁴ 4!` (`card_signedPerm`); the number `s` of the critical set of `V^r_Λ` is a
  parameter (the Core's `c₉ M⁻¹⁰`, `prop:box-general`), as in `boxFactor`.
* `ε_n` enters as the real number `(ε_n).toReal`, as in `boxTestFactorAt`.

## References

* Core, `sec:normalised-weight`, `def:box-weight`, `eq:box-weight`, `eq:r-prime`,
  `lem:r-normalisation`, `def:box-background`, `def:soft-test`, `def:r-operation`,
  `eq:joint-operation`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **There are `384` isometries `r`** (Core, `def:r-operation`: "one of the `384` signed
permutations `r_X`"), over which the operation is averaged: the signed permutations of the four
axes. -/
theorem card_signedPerm : Fintype.card (SignedPerm (Fin 4)) = 384 := by
  rw [SignedPerm.card]
  rfl

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {G : GaugeGroup N} [CompactSpace G.carrier]

section Weight

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)

/-- **The bonds of `T^{(n)}` with an end in the box `Λ_X`** (Core, `def:box-weight`). -/
abbrev treatedBoxBonds : Finset (Fin 4 × Site (C.cellNum n)) :=
  C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X)

/-- **The points of `T^{(n)}` in the box `Λ_X`**, whose gauge transformations `ν̄_X` averages
over (Core, `def:box-weight`(iii)). -/
abbrev treatedBoxPoints : Finset (Site (C.cellNum n)) :=
  (C.cells n ℓ.ord_le).pointsIn (ℓ.treatedBox P.toOperationParams X)

/-- **The gauge tree `G_r` of the box of `X`** (Core, `def:box-background`(ii)), for the isometry
`r` the signed permutation `R` of the axes. -/
abbrev boxGaugeTreeAt (R : SignedPerm (Fin 4)) : Finset (Fin 4 × Site (C.cellNum n)) :=
  gaugeTree (LatticeSymm.ofSignedPerm R) (ℓ.treatedBoxPoints P X)

/-- **The background `V^r_Λ` of the box of `X`** (Core, `def:box-background`(iii)) at the field
`V_n`, for the isometry `R` and the number `s` of the critical set. -/
abbrev boxBackgroundAt (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) :
    GField G (C.cellNum n) :=
  𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V

theorem boxBackgroundAt_def (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) :
    ℓ.boxBackgroundAt P X 𝔫 R s V =
      𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V :=
  rfl

/-- **The weight is defined** at the field `V_n`: `V^r_Λ` is defined, `‖V'(b) - 1‖ < 1` on the bonds
with an end in `Λ_X`, `V' = V_n (V^r_Λ)⁻¹` (the logarithm converges), and `U_{n,X}(V_n)` is defined
(`CubeTestParams.IsBoxWeightDefined` at the box of `X`). -/
def IsBoxWeightDefined (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) : Prop :=
  𝔫.cubeTest.IsBoxWeightDefined 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V

/-- The cut-off factor `∏_b χ̄(‖(1/i) log V'(b)‖/(M₀ ε_n))` of the weight (Core, `eq:box-weight`),
`V' = V_n (V^r_Λ)⁻¹`, the product over the bonds with an end in `Λ_X`
(`CubeTestParams.boxWeightCutoff` at the box of `X`). -/
def boxWeightCutoff (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) : ℝ :=
  𝔫.cubeTest.boxWeightCutoff 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) 𝔫.κs
    (P.M₀ * (𝔫.ε n).toReal) V

/-- The weighted action `A(ζ_X, U_{n,X}(V_n))` of the weight (Core, `eq:box-weight`), the real part
of `plaquetteAction` (it is real, `im_plaquetteAction_eq_zero`). -/
def boxWeightAction (V : GField G (C.cellNum n)) : ℝ :=
  (plaquetteAction (ℓ.boxActionWeight X)
    ((𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) V).extend
      1).toConfig).re

/-- The cut-off factor of the weight where the weight is defined (`IsBoxWeightDefined`), and `0`
elsewhere: the factor of `w^r_X` other than the exponential (`boxWeight`), which is also the factor
`k^r_X` of `eq:box-density` in the gauge of `G_r` (`boxDensityCutoff`). -/
def boxWeightCutoffOn (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) : ℝ :=
  {V | ℓ.IsBoxWeightDefined P X 𝔫 R s V}.indicator (ℓ.boxWeightCutoff P X 𝔫 R s) V

variable {ℓ P X 𝔫} in
/-- Where the weight is defined, `boxWeightCutoffOn` is the cut-off factor. -/
theorem boxWeightCutoffOn_of_isBoxWeightDefined {R : SignedPerm (Fin 4)} {s : ℝ}
    {V : GField G (C.cellNum n)} (h : ℓ.IsBoxWeightDefined P X 𝔫 R s V) :
    ℓ.boxWeightCutoffOn P X 𝔫 R s V = ℓ.boxWeightCutoff P X 𝔫 R s V :=
  Set.indicator_of_mem h _

variable {ℓ P X 𝔫} in
/-- Where the weight is not defined, `boxWeightCutoffOn` is `0`. -/
theorem boxWeightCutoffOn_of_not_isBoxWeightDefined {R : SignedPerm (Fin 4)} {s : ℝ}
    {V : GField G (C.cellNum n)} (h : ¬ℓ.IsBoxWeightDefined P X 𝔫 R s V) :
    ℓ.boxWeightCutoffOn P X 𝔫 R s V = 0 :=
  Set.indicator_of_notMem h _

/-- **The weight of the box `w^r_X`** (Core, `def:box-weight`(i), `eq:box-weight`):
`∏_b χ̄(‖(1/i) log V'(b)‖/(M₀ ε_n)) exp(-A(ζ_X, U_{n,X}(V_n))/g_n²)` where it is defined
(`IsBoxWeightDefined`), and `0` elsewhere (`boxWeightCutoffOn`). -/
def boxWeight (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) : ℝ :=
  ℓ.boxWeightCutoffOn P X 𝔫 R s V * Real.exp (-ℓ.boxWeightAction X 𝔫 V / 𝔫.g n ^ 2)

/-- **The hypotheses under which the weight `w^r_X` and the measure `ν^r_X` of the box are Borel**
in the field, for one isometry `r`: `U_{n,X}` is continuous where it is defined
(`IsFreeMinimiserContinuous`, the parent shared with the hypotheses `IsBoxMeasurable` of the factor
of the box), the background `V^r_Λ` is a Borel function of the field, and the set where it is
defined is Borel.

The Core leaves the measurability of `V^r_Λ` implicit.  `V^r_Λ` involves no choice: it is the
unique critical small extension equal to `1` on `G_r`, and the junk value `V_n` where there is not
exactly one (`CubeTestParams.boxBackground`).  It and its domain are Borel as soon as the critical
`s`-small fields form a closed set (`CubeTestParams.measurable_boxBackground_of_isClosed`,
`CubeTestParams.measurableSet_hasBoxBackground_of_isClosed`), which holds for the Core's
`s = c₉ M^{-10}` by the analyticity of the least action near the fields with regular data
(`lem:data-action`(i), `exists_isFreeDataConstants_isCriticalClosedConstants`;
`IsBoxWeightMeasurable.of_isClosed`).  At the box of a small and old component the
hypotheses hold for every `r`: `IsSmallOld.isBoxWeightMeasurable` (`Core/TreatedBoxRegion.lean`)
derives them from `IsSmallOld` (which gives `1 ≤ n` and `XZ` shorter than the torus), numbers
`𝔫` in a `HistoryTests.MinimiserSetting` (which makes `𝔫.cubeTest` the
`K.cubeTestParams` of `prop:free-data` and carries the hypotheses of
`CubeTestParams.isFreeMinimiserContinuous` on `XZ`), the constant `c₉` of
`IsCriticalClosedConstants` and `0 ≤ s ≤ c₉ M^{-10}`.
`CubeTestParams.IsBoxMinimiserMeasurable` asks for the measurability of
`U^r_0 = U_{n,X}(V^r_Λ)`, which does not give that of `V^r_Λ`. -/
structure IsBoxWeightMeasurable (R : SignedPerm (Fin 4)) (s : ℝ) : Prop extends
    𝔫.cubeTest.IsFreeMinimiserContinuous 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) where
  /-- `V^r_Λ` is a Borel function of the field. -/
  measurable_boxBackground : Measurable (ℓ.boxBackgroundAt P X 𝔫 R s)
  /-- The set where `V^r_Λ` is defined is Borel. -/
  measurableSet_hasBoxBackground : MeasurableSet {V | 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le
    ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s
    (LatticeSymm.ofSignedPerm R) V}

variable {ℓ P X 𝔫}

/-- **The hypotheses `IsBoxWeightMeasurable` from the closedness of the critical small fields**
(`CubeTestParams.criticalSmallSet`): `V^r_Λ` and its domain are then Borel
(`CubeTestParams.measurable_boxBackground_of_isClosed`,
`CubeTestParams.measurableSet_hasBoxBackground_of_isClosed`). -/
theorem IsBoxWeightMeasurable.of_isClosed {R : SignedPerm (Fin 4)} {s : ℝ}
    (hc : 𝔫.cubeTest.IsFreeMinimiserContinuous 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
    (hcrit : IsClosed (𝔫.cubeTest.criticalSmallSet 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s)) :
    ℓ.IsBoxWeightMeasurable P X 𝔫 R s :=
  { hc with
    measurable_boxBackground :=
      CubeTestParams.measurable_boxBackground_of_isClosed _ _ _ _ _ _ _ _ hcrit
    measurableSet_hasBoxBackground :=
      CubeTestParams.measurableSet_hasBoxBackground_of_isClosed _ _ _ _ _ _ _ _ hcrit }

variable {R : SignedPerm (Fin 4)} {s : ℝ}

/-- `A(ζ_X, U_{n,X}(V_n)) ≥ 0`: the weight `ζ_X` is nonnegative and `U_{n,X}(V_n)` is a gauge
field (`lem:action`(i)). -/
theorem boxWeightAction_nonneg [NeZero N] (V : GField G (C.cellNum n)) :
    0 ≤ ℓ.boxWeightAction X 𝔫 V :=
  re_plaquetteAction_nonneg (fun p ↦ (boxActionWeight_mem_Icc p).1)
    (GField.isGField_toConfig _).gauge

/-- The cut-off factor lies in `[0, 1]`. -/
theorem boxWeightCutoff_mem_Icc (V : GField G (C.cellNum n)) :
    ℓ.boxWeightCutoff P X 𝔫 R s V ∈ Set.Icc (0 : ℝ) 1 :=
  unitInterval.prod_mem fun _ _ ↦ ⟨softChiReal_nonneg _ _, softChiReal_le_one _ _⟩

/-- The cut-off factor, `0` where the weight is not defined, lies in `[0, 1]`. -/
theorem boxWeightCutoffOn_mem_Icc (V : GField G (C.cellNum n)) :
    ℓ.boxWeightCutoffOn P X 𝔫 R s V ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : ℓ.IsBoxWeightDefined P X 𝔫 R s V
  · rw [boxWeightCutoffOn_of_isBoxWeightDefined h]
    exact boxWeightCutoff_mem_Icc V
  · rw [boxWeightCutoffOn_of_not_isBoxWeightDefined h]
    exact ⟨le_rfl, zero_le_one⟩

/-- **`w^r_X ∈ [0, 1]`.** -/
theorem boxWeight_mem_Icc [NeZero N] (V : GField G (C.cellNum n)) :
    ℓ.boxWeight P X 𝔫 R s V ∈ Set.Icc (0 : ℝ) 1 :=
  unitInterval.mul_mem (boxWeightCutoffOn_mem_Icc V) ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (boxWeightAction_nonneg V)) (sq_nonneg _))⟩

variable {V : GField G (C.cellNum n)}

theorem boxWeight_of_isBoxWeightDefined (h : ℓ.IsBoxWeightDefined P X 𝔫 R s V) :
    ℓ.boxWeight P X 𝔫 R s V =
      ℓ.boxWeightCutoff P X 𝔫 R s V * Real.exp (-ℓ.boxWeightAction X 𝔫 V / 𝔫.g n ^ 2) := by
  rw [boxWeight, boxWeightCutoffOn_of_isBoxWeightDefined h]

theorem boxWeight_of_not_isBoxWeightDefined (h : ¬ℓ.IsBoxWeightDefined P X 𝔫 R s V) :
    ℓ.boxWeight P X 𝔫 R s V = 0 := by
  rw [boxWeight, boxWeightCutoffOn_of_not_isBoxWeightDefined h, zero_mul]

/-- **Where the weight of the box does not vanish**: where it is defined and its cut-off factor
does not vanish, the exponential of the action being positive. -/
theorem boxWeight_ne_zero_iff {V : GField G (C.cellNum n)} :
    ℓ.boxWeight P X 𝔫 R s V ≠ 0 ↔
      ℓ.IsBoxWeightDefined P X 𝔫 R s V ∧ ℓ.boxWeightCutoff P X 𝔫 R s V ≠ 0 := by
  by_cases h : ℓ.IsBoxWeightDefined P X 𝔫 R s V
  · rw [boxWeight_of_isBoxWeightDefined h, mul_ne_zero_iff, and_iff_left (Real.exp_pos _).ne',
      and_iff_right h]
  · rw [boxWeight_of_not_isBoxWeightDefined h, ne_self_iff_false, false_iff]
    exact fun h' ↦ h h'.1

/-- **The support of the weight of the box** (Core, `def:history`(iii)(c): "`w^r_Y(V) ≠ 0`, that
is, the logarithms and the configuration of `eq:box-weight` are defined and none of its cut-offs
vanishes"): `CubeTestParams.IsBoxWeightSupport` at the box of `X`, with the cut-offs at the scale
`M₀ ε_n`, holds iff `w^r_X(V_n) ≠ 0`. -/
theorem isBoxWeightSupport_iff {V : GField G (C.cellNum n)} :
    𝔫.cubeTest.IsBoxWeightSupport 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) 𝔫.κs
        (P.M₀ * (𝔫.ε n).toReal) V ↔ ℓ.boxWeight P X 𝔫 R s V ≠ 0 :=
  boxWeight_ne_zero_iff.symm

end Weight

/-! ### The measures `ν^r_X`, `ν_X` and `ν̄_X` -/

section Measures

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)

/-- **The Haar measure of the fields on the bonds with an end in `Λ_X` which equal `1` on `G_r`**
(Core, `def:box-weight`(ii)): the product of the Haar measures of the bonds off `G_r` and of the
Dirac masses at `1` on `G_r` (`Measure.piDiracOn`). -/
def boxHaar (G : GaugeGroup N) [CompactSpace G.carrier] (R : SignedPerm (Fin 4)) :
    Measure (ℓ.treatedBoxBonds P X → G.carrier) :=
  Measure.piDiracOn {b | b.1 ∈ ℓ.boxGaugeTreeAt P X R} 1 (haar G)

instance (R : SignedPerm (Fin 4)) : IsProbabilityMeasure (ℓ.boxHaar P X G R) := by
  unfold boxHaar
  infer_instance

/-- **The measure `w^r_X · boxHaar`** (Core, `def:box-weight`(ii)) at the outer field `V`: the
measure with the density `w^r_X`, at the field glued from the values on the bonds with an end in
`Λ_X` and `V`, with respect to `boxHaar`; its total mass is `𝒩^r_X`
(`boxNormaliser`). -/
def boxWeightedHaar (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) :
    Measure (ℓ.treatedBoxBonds P X → G.carrier) :=
  (ℓ.boxHaar P X G R).withDensity fun v ↦ ENNReal.ofReal (ℓ.boxWeight P X 𝔫 R s (GField.glue _ v V))

/-- **The normalisation `𝒩^r_X`** (Core, `def:box-weight`(ii)): the total mass of
`w^r_X · boxHaar`, that is the integral of the weight `w^r_X` of the field glued from the values
`v` on the bonds with an end in `Λ_X` and the outer field `V` against the Haar measure of the fields
equal to `1` on `G_r` (`boxNormaliser_eq_lintegral`). -/
def boxNormaliser (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) : ℝ≥0∞ :=
  ℓ.boxWeightedHaar P X 𝔫 R s V Set.univ

/-- **The measure `ν^r_X`** (Core, `def:box-weight`(ii)) at the outer field `V`: the measure with
the density `w^r_X/𝒩^r_X` with respect to `boxHaar`, a probability measure where `𝒩^r_X ≠ 0`
(`isProbabilityMeasure_boxMeasureAt`) and `0` where `𝒩^r_X = 0`. -/
def boxMeasureAt (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) :
    Measure (ℓ.treatedBoxBonds P X → G.carrier) :=
  (ℓ.boxNormaliser P X 𝔫 R s V)⁻¹ • ℓ.boxWeightedHaar P X 𝔫 R s V

/-- **The Haar measure of the gauge transformations of the points of `T^{(n)}` in `Λ_X`** (Core,
`def:box-weight`(iii)): the product of the Haar measures at the points in `Λ_X` and of the Dirac
masses at `1` at the other points (`GaugeTransform.haarOn`). -/
def boxGaugeHaar (G : GaugeGroup N) [CompactSpace G.carrier] :
    Measure (GaugeTransform G.carrier (C.cellNum n)) :=
  GaugeTransform.haarOn G (ℓ.treatedBoxPoints P X)

/-- **The measure `ν̄^r_X`** (Core, `def:box-weight`(iii)) at the outer field `V`: the image of
`ν^r_X ⊗ Haar(u)` under `(v, u) ↦ u • v`, `u` the gauge transformations of the points in `Λ_X`,
that is the average of `ν^r_X` over `Haar(u)` (`Measure.smulAverage`). -/
def boxMeasureGaugeAt (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) :
    Measure (ℓ.treatedBoxBonds P X → G.carrier) :=
  (ℓ.boxMeasureAt P X 𝔫 R s V).smulAverage (ℓ.boxGaugeHaar P X G)

/-- **The operation `𝐑'_X` at the orientation `r`** (Core, `def:box-weight`(iv), `eq:r-prime`):
`𝐑'_X τ = ν^r_X(·; V^out_n) ⊗ τ^out`, the field on the bonds with an end in `Λ_X` resampled with
the law `ν^r_X` (`GField.resample`). -/
def rPrimeAt (R : SignedPerm (Fin 4)) (s : ℝ) (τ : Measure (GField G (C.cellNum n))) :
    Measure (GField G (C.cellNum n)) :=
  GField.resample (ℓ.treatedBoxBonds P X) (ℓ.boxMeasureAt P X 𝔫 R s) τ

/-- **The operation `𝐑̄'_X` at the orientation `r`** (Core, `def:box-weight`(iv), `eq:r-prime`):
`𝐑̄'_X τ = ν̄^r_X(·; V^out_n) ⊗ τ^out`. -/
def rPrimeGaugeAt (R : SignedPerm (Fin 4)) (s : ℝ) (τ : Measure (GField G (C.cellNum n))) :
    Measure (GField G (C.cellNum n)) :=
  GField.resample (ℓ.treatedBoxBonds P X) (ℓ.boxMeasureGaugeAt P X 𝔫 R s) τ

variable {ℓ P X 𝔫} {R : SignedPerm (Fin 4)} {s : ℝ} {τ : Measure (GField G (C.cellNum n))}

/-- The total mass of `w^r_X · boxHaar` is `𝒩^r_X`. -/
theorem boxWeightedHaar_apply_univ (V : GField G (C.cellNum n)) :
    ℓ.boxWeightedHaar P X 𝔫 R s V Set.univ = ℓ.boxNormaliser P X 𝔫 R s V :=
  rfl

/-- **`𝒩^r_X` is the integral of `w^r_X`** (Core, `def:box-weight`(ii)) against the Haar measure
of the fields equal to `1` on `G_r`. -/
theorem boxNormaliser_eq_lintegral (V : GField G (C.cellNum n)) :
    ℓ.boxNormaliser P X 𝔫 R s V =
      ∫⁻ v, ENNReal.ofReal (ℓ.boxWeight P X 𝔫 R s (GField.glue _ v V)) ∂ℓ.boxHaar P X G R := by
  rw [boxNormaliser, boxWeightedHaar, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]

/-- **Where `𝒩^r_X ≠ 0`, the background `V^r_Λ` is defined** (Core, `def:box-weight`(i), (ii)): the
weight vanishes where it is not, and its domain reads the outer field only
(`CubeTestParams.hasBoxBackground_glue`). -/
theorem hasBoxBackground_of_boxNormaliser_ne_zero {V : GField G (C.cellNum n)}
    (h : ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V := by
  by_contra hV
  refine h ((boxNormaliser_eq_lintegral V).trans (lintegral_eq_zero_of_ae_eq_zero
    (.of_forall fun v ↦ ENNReal.ofReal_eq_zero.2 (boxWeight_of_not_isBoxWeightDefined
      fun hw ↦ hV ?_).le)))
  exact CubeTestParams.hasBoxBackground_glue.1 hw.hasBoxBackground

/-- `𝒩^r_X ≤ 1`, since `w^r_X ≤ 1`. -/
theorem boxNormaliser_le_one [NeZero N] (V : GField G (C.cellNum n)) :
    ℓ.boxNormaliser P X 𝔫 R s V ≤ 1 :=
  (boxNormaliser_eq_lintegral V).trans_le <|
    (lintegral_mono fun v ↦ ENNReal.ofReal_le_one.2 (boxWeight_mem_Icc _).2).trans_eq (by simp)

/-- `𝒩^r_X` is finite. -/
theorem boxNormaliser_ne_top [NeZero N] (V : GField G (C.cellNum n)) :
    ℓ.boxNormaliser P X 𝔫 R s V ≠ ∞ :=
  ((boxNormaliser_le_one V).trans_lt ENNReal.one_lt_top).ne

instance [NeZero N] (V : GField G (C.cellNum n)) :
    IsFiniteMeasure (ℓ.boxWeightedHaar P X 𝔫 R s V) :=
  ⟨by rw [boxWeightedHaar_apply_univ]; exact (boxNormaliser_ne_top V).lt_top⟩

/-- `ν^r_X` is the normalised measure `(μ univ)⁻¹ • μ` of `μ = w^r_X · boxHaar`. -/
theorem boxMeasureAt_eq (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureAt P X 𝔫 R s V =
      (ℓ.boxWeightedHaar P X 𝔫 R s V Set.univ)⁻¹ • ℓ.boxWeightedHaar P X 𝔫 R s V :=
  rfl

/-- **`ν^r_X` is a probability measure or zero.** -/
instance (V : GField G (C.cellNum n)) :
    IsZeroOrProbabilityMeasure (ℓ.boxMeasureAt P X 𝔫 R s V) := by
  rw [boxMeasureAt_eq]
  infer_instance

/-- **`ν^r_X` is a probability measure where `𝒩^r_X ≠ 0`** (Core, `lem:r-normalisation`(i)). -/
theorem isProbabilityMeasure_boxMeasureAt [NeZero N] {V : GField G (C.cellNum n)}
    (h : ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) : IsProbabilityMeasure (ℓ.boxMeasureAt P X 𝔫 R s V) := by
  have : NeZero (ℓ.boxWeightedHaar P X 𝔫 R s V) := ⟨Measure.measure_univ_ne_zero.1 h⟩
  rw [boxMeasureAt_eq]
  infer_instance

/-- The total mass of `ν^r_X` is at most one. -/
theorem boxMeasureAt_apply_univ_le_one (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureAt P X 𝔫 R s V Set.univ ≤ 1 :=
  prob_le_one

instance : IsProbabilityMeasure (ℓ.boxGaugeHaar P X G) := by
  unfold boxGaugeHaar
  infer_instance

/-- The total mass of `ν̄^r_X` is that of `ν^r_X`. -/
theorem boxMeasureGaugeAt_apply_univ (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureGaugeAt P X 𝔫 R s V Set.univ = ℓ.boxMeasureAt P X 𝔫 R s V Set.univ := by
  rw [boxMeasureGaugeAt, Measure.smulAverage_apply_univ,
    measure_univ (μ := ℓ.boxGaugeHaar P X G), mul_one]

/-- The total mass of `ν̄^r_X` is at most one. -/
theorem boxMeasureGaugeAt_apply_univ_le_one (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureGaugeAt P X 𝔫 R s V Set.univ ≤ 1 :=
  (boxMeasureGaugeAt_apply_univ V).trans_le (boxMeasureAt_apply_univ_le_one V)

/-- **`ν̄^r_X` is a probability measure where `𝒩^r_X ≠ 0`** (Core, `lem:r-normalisation`(i)). -/
theorem isProbabilityMeasure_boxMeasureGaugeAt [NeZero N] {V : GField G (C.cellNum n)}
    (h : ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    IsProbabilityMeasure (ℓ.boxMeasureGaugeAt P X 𝔫 R s V) := by
  have := isProbabilityMeasure_boxMeasureAt h
  unfold boxMeasureGaugeAt
  infer_instance

/-! The measures of the box read the outer field only off the bonds with an end in `Λ_X` (Core,
`def:box-weight`(ii): `ν^r_X` depends on the field `V^out_n` of these bonds only). -/

@[simp]
theorem boxWeightedHaar_glue (v : ℓ.treatedBoxBonds P X → G.carrier)
    (V : GField G (C.cellNum n)) :
    ℓ.boxWeightedHaar P X 𝔫 R s (GField.glue _ v V) = ℓ.boxWeightedHaar P X 𝔫 R s V := by
  simp [boxWeightedHaar]

@[simp]
theorem boxNormaliser_glue (v : ℓ.treatedBoxBonds P X → G.carrier)
    (V : GField G (C.cellNum n)) :
    ℓ.boxNormaliser P X 𝔫 R s (GField.glue _ v V) = ℓ.boxNormaliser P X 𝔫 R s V := by
  rw [boxNormaliser, boxWeightedHaar_glue, boxNormaliser]

@[simp]
theorem boxMeasureAt_glue (v : ℓ.treatedBoxBonds P X → G.carrier)
    (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureAt P X 𝔫 R s (GField.glue _ v V) = ℓ.boxMeasureAt P X 𝔫 R s V := by
  rw [boxMeasureAt, boxWeightedHaar_glue, boxNormaliser_glue, boxMeasureAt]

/-- **`ν̄^r_X` reads the outer field only off the bonds with an end in `Λ_X`.** -/
@[simp]
theorem boxMeasureGaugeAt_glue (v : ℓ.treatedBoxBonds P X → G.carrier)
    (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureGaugeAt P X 𝔫 R s (GField.glue _ v V) = ℓ.boxMeasureGaugeAt P X 𝔫 R s V := by
  rw [boxMeasureGaugeAt, boxMeasureAt_glue, boxMeasureGaugeAt]

/-- **`𝐑'^r_X τ` depends on `τ` only through `τ^out`** (Core, `eq:r-prime`). -/
theorem rPrimeAt_congr_outer {τ' : Measure (GField G (C.cellNum n))}
    (h : τ.map (GField.restrictCompl (ℓ.treatedBoxBonds P X)) =
      τ'.map (GField.restrictCompl (ℓ.treatedBoxBonds P X))) :
    ℓ.rPrimeAt P X 𝔫 R s τ = ℓ.rPrimeAt P X 𝔫 R s τ' :=
  GField.resample_congr_outer_of_le ENNReal.one_ne_top boxMeasureAt_apply_univ_le_one
    boxMeasureAt_glue h

/-- **`𝐑̄'^r_X τ` depends on `τ` only through `τ^out`** (Core, `eq:r-prime`). -/
theorem rPrimeGaugeAt_congr_outer {τ' : Measure (GField G (C.cellNum n))}
    (h : τ.map (GField.restrictCompl (ℓ.treatedBoxBonds P X)) =
      τ'.map (GField.restrictCompl (ℓ.treatedBoxBonds P X))) :
    ℓ.rPrimeGaugeAt P X 𝔫 R s τ = ℓ.rPrimeGaugeAt P X 𝔫 R s τ' :=
  GField.resample_congr_outer_of_le ENNReal.one_ne_top boxMeasureGaugeAt_apply_univ_le_one
    boxMeasureGaugeAt_glue h

/-- **`𝐑'^r_X τ` is s-finite** for an s-finite `τ`. -/
instance [SFinite τ] : SFinite (ℓ.rPrimeAt P X 𝔫 R s τ) :=
  GField.sFinite_resample ENNReal.one_ne_top boxMeasureAt_apply_univ_le_one

/-- **`𝐑̄'^r_X τ` is s-finite** for an s-finite `τ`. -/
instance [SFinite τ] : SFinite (ℓ.rPrimeGaugeAt P X 𝔫 R s τ) :=
  GField.sFinite_resample ENNReal.one_ne_top boxMeasureGaugeAt_apply_univ_le_one

/-- **`𝐑'^r_X τ` is finite** for a finite `τ`. -/
instance [IsFiniteMeasure τ] : IsFiniteMeasure (ℓ.rPrimeAt P X 𝔫 R s τ) :=
  GField.isFiniteMeasure_resample ENNReal.one_ne_top boxMeasureAt_apply_univ_le_one

/-- **`𝐑̄'^r_X τ` is finite** for a finite `τ`. -/
instance [IsFiniteMeasure τ] : IsFiniteMeasure (ℓ.rPrimeGaugeAt P X 𝔫 R s τ) :=
  GField.isFiniteMeasure_resample ENNReal.one_ne_top boxMeasureGaugeAt_apply_univ_le_one

/-- Almost every gauge transformation of `boxGaugeHaar` is trivial off the points in `Λ_X`. -/
theorem ae_boxGaugeHaar_mem_trivialOff :
    ∀ᵐ u ∂ℓ.boxGaugeHaar P X G, u ∈ GaugeTransform.trivialOff
      (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n))) :=
  GaugeTransform.ae_haarOn_mem_trivialOff G _

/-- The bonds with an end in `Λ_X` contain the bonds at the points of `T^{(n)}` in `Λ_X`. -/
theorem containsBondsAt_treatedBoxBonds :
    GField.ContainsBondsAt (ℓ.treatedBoxBonds P X)
      (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n))) :=
  GField.containsBondsAt_iff.2 fun _ hb ↦
    Scales.mem_bondsMeeting.2 (hb.imp CubeGrid.mem_pointsIn.1 CubeGrid.mem_pointsIn.1)

end Measures

/-! ### Measurability -/

section Measurability

variable {ℓ} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
  {R : SignedPerm (Fin 4)} {s : ℝ}

/-- The weighted action of `U_{n,X}` through the plaquette deviations:
`A(ζ_X, U) = ∑_{p} ζ_X(p) · ½ |U(∂p) - 1|²`. -/
theorem boxWeightAction_eq [NeZero N] (V : GField G (C.cellNum n)) :
    ℓ.boxWeightAction X 𝔫 V = ∑ x, ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then
      ℓ.boxActionWeight X (x, μ, ν) * (1 / 2 * (plaqDev
        ((𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) V).extend 1)
        (x, μ, ν) : ℝ) ^ 2) else 0 :=
  re_plaquetteAction_eq _ (GField.isGField_toConfig _).gauge

/-- **The weighted action of `U_{n,X}` is continuous where `U_{n,X}` is defined**, under
`IsFreeMinimiserContinuous`. -/
theorem continuousOn_boxWeightAction [NeZero N]
    (h : 𝔫.cubeTest.IsFreeMinimiserContinuous 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) :
    ContinuousOn (ℓ.boxWeightAction X 𝔫)
      {V | 𝔫.cubeTest.IsFreeDefined 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) V} := by
  rw [show ℓ.boxWeightAction X 𝔫 = _ from funext boxWeightAction_eq]
  refine continuousOn_finsetSum _ fun x _ ↦ continuousOn_finsetSum _ fun μ _ ↦
    continuousOn_finsetSum _ fun ν _ ↦ ?_
  split_ifs
  · exact continuousOn_const.mul (continuousOn_const.mul
      ((NNReal.continuous_coe.comp_continuousOn (h.continuousOn_plaqDev _)).pow 2))
  · exact continuousOn_const

/-- The action in Core `eq:box-weight` is Borel whenever the chosen minimiser is. -/
theorem measurable_boxWeightAction
    (hU : Measurable (𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))) :
    Measurable (ℓ.boxWeightAction X 𝔫) :=
  Complex.continuous_re.measurable.comp ((continuous_plaquetteAction _).measurable.comp
    (GField.continuous_toConfig.measurable.comp
      ((SupportField.continuous_extend 1).measurable.comp hU)))

section Composition

variable {α : Type*} [MeasurableSpace α] {f : α → GField G (C.cellNum n)}
  (hf : Measurable f) (hbg : Measurable (ℓ.boxBackgroundAt P X 𝔫 R s ∘ f))

include hf hbg

/-- The domain of `eq:box-weight` along a measurable field with a measurable background, defined
on a measurable set. -/
theorem measurableSet_isBoxWeightDefined_comp
    (hB : MeasurableSet {x | 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s
      (LatticeSymm.ofSignedPerm R) (f x)})
    (hD : MeasurableSet {V | 𝔫.cubeTest.IsFreeDefined 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) V}) :
    MeasurableSet {x | ℓ.IsBoxWeightDefined P X 𝔫 R s (f x)} := by
  simp only [IsBoxWeightDefined, CubeTestParams.isBoxWeightDefined_iff, Set.ofPred_and,
    Set.ofPred_forall]
  exact hB.inter ((MeasurableSet.iInter fun b ↦ .iInter fun _ ↦ measurableSet_lt
    (hf.bondDeviation hbg b) measurable_const).inter (hD.preimage hf))

/-- The cut-offs of `eq:box-weight` along a measurable field with measurable background. -/
theorem measurable_boxWeightCutoff_comp :
    Measurable (ℓ.boxWeightCutoff P X 𝔫 R s ∘ f) :=
  Finset.measurable_prod _ fun b _ ↦ (continuous_softChiReal _).measurable.comp
    ((hf.bondLog hbg b).norm.div_const _)

/-- Measurability of `w^r_X` along a map of fields (Core, `eq:box-weight`).
Only the background along the map and the set where it is defined need to be measurable. -/
theorem measurable_boxWeight_comp
    (hB : MeasurableSet {x | 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s
      (LatticeSymm.ofSignedPerm R) (f x)})
    (hD : MeasurableSet {V | 𝔫.cubeTest.IsFreeDefined 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) V})
    (hA : Measurable (ℓ.boxWeightAction X 𝔫)) :
    Measurable (ℓ.boxWeight P X 𝔫 R s ∘ f) :=
  ((measurable_boxWeightCutoff_comp hf hbg).indicator
    (measurableSet_isBoxWeightDefined_comp hf hbg hB hD)).mul
    (Real.measurable_exp.comp ((hA.comp hf).neg.div_const _))

end Composition

/-- The set where the weight of the box is defined is measurable. -/
theorem measurableSet_isBoxWeightDefined (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    MeasurableSet {V | ℓ.IsBoxWeightDefined P X 𝔫 R s V} :=
  measurableSet_isBoxWeightDefined_comp measurable_id H.measurable_boxBackground
    H.measurableSet_hasBoxBackground H.isClosed.measurableSet

/-- The cut-off factor of the weight is a Borel function of the field where the background
`V^r_Λ` is. -/
theorem measurable_boxWeightCutoff (h : Measurable (ℓ.boxBackgroundAt P X 𝔫 R s)) :
    Measurable (ℓ.boxWeightCutoff P X 𝔫 R s) :=
  measurable_boxWeightCutoff_comp measurable_id h

/-- **The weight `w^r_X` of the box is a Borel function of the field**, under
`IsBoxWeightMeasurable`. -/
theorem measurable_boxWeight [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    Measurable (ℓ.boxWeight P X 𝔫 R s) := by
  classical
  refine measurable_boxWeight_comp measurable_id H.measurable_boxBackground
    H.measurableSet_hasBoxBackground H.isClosed.measurableSet ?_
  set D := {V | 𝔫.cubeTest.IsFreeDefined 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) V}
  have hA : ContinuousOn (ℓ.boxWeightAction X 𝔫) Dᶜ := by
    let U : SupportField G ((C.pi n ℓ.ord_le).unionSites X) := 1
    exact (continuousOn_const (c := (plaquetteAction (ℓ.boxActionWeight X)
      (U.extend 1).toConfig).re)).congr fun V hV ↦ by
        rw [boxWeightAction, CubeTestParams.freeMinimiser_of_not_isFreeDefined hV]
  rw [← Set.piecewise_same D (ℓ.boxWeightAction X 𝔫)]
  exact (continuousOn_boxWeightAction H.toIsFreeMinimiserContinuous).measurable_piecewise
    hA H.isClosed.measurableSet

/-- The weight of the field glued from the values `v` on the bonds with an end in `Λ_X` and the
outer field `V` is a Borel function of the pair `(V, v)`. -/
theorem measurable_boxWeight_glue [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    Measurable fun p : GField G (C.cellNum n) × (ℓ.treatedBoxBonds P X → G.carrier) ↦
      ENNReal.ofReal (ℓ.boxWeight P X 𝔫 R s (GField.glue _ p.2 p.1)) :=
  ENNReal.measurable_ofReal.comp ((measurable_boxWeight H).comp
    ((GField.measurable_glue _).comp measurable_swap))

/-- The weight of the field glued from the values `v` on the bonds with an end in `Λ_X` and a fixed
outer field `V` is a Borel function of `v`, under `IsBoxWeightMeasurable`. -/
theorem measurable_boxWeight_glue_left [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (V : GField G (C.cellNum n)) :
    Measurable fun v : ℓ.treatedBoxBonds P X → G.carrier ↦
      ℓ.boxWeight P X 𝔫 R s (GField.glue _ v V) :=
  (measurable_boxWeight H).comp (GField.measurable_glue_left V)

/-- The weight of the field glued from the values `v` on the bonds with an end in `Λ_X` and a fixed
outer field `V` at which the background exists is a Borel function of `v` (Core, `eq:box-weight`),
if the minimiser and the set where it is defined are.  The background does not depend on `v`, so
this asks neither for `IsBoxWeightMeasurable` nor for continuity up to gauge. -/
theorem measurable_boxWeight_glue_left_of_hasBoxBackground {V : GField G (C.cellNum n)}
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)
    (hD : MeasurableSet {V | 𝔫.cubeTest.IsFreeDefined 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) V})
    (hU : Measurable (𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))) :
    Measurable fun v : ℓ.treatedBoxBonds P X → G.carrier ↦
      ℓ.boxWeight P X 𝔫 R s (GField.glue _ v V) := by
  refine measurable_boxWeight_comp (GField.measurable_glue_left V) ?_ ?_ hD
    (measurable_boxWeightAction hU)
  · simp only [Function.comp_def, CubeTestParams.boxBackground_glue hV]
    exact measurable_const
  · exact MeasurableSet.univ.congr (Set.eq_univ_of_forall fun _ ↦
      CubeTestParams.hasBoxBackground_glue.2 hV).symm

variable (ℓ P X 𝔫 R s) in
/-- **`w^r_X · boxHaar` as a kernel** from the outer field to the values on the bonds with an end
in `Λ_X`: the kernel with the density `(V, v) ↦ w^r_X(glue v V)` with respect to the constant
kernel `boxHaar` (`Kernel.withDensity`).  It is `boxWeightedHaar` under `IsBoxWeightMeasurable`
(`boxWeightedHaarKernel_apply`), and `0` where the density is not measurable. -/
def boxWeightedHaarKernel :
    Kernel (GField G (C.cellNum n)) (ℓ.treatedBoxBonds P X → G.carrier) :=
  Kernel.withDensity (Kernel.const _ (ℓ.boxHaar P X G R)) fun V v ↦
    ENNReal.ofReal (ℓ.boxWeight P X 𝔫 R s (GField.glue _ v V))

/-- Under `IsBoxWeightMeasurable`, the kernel `boxWeightedHaarKernel` is `w^r_X · boxHaar`. -/
theorem boxWeightedHaarKernel_apply [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (V : GField G (C.cellNum n)) :
    ℓ.boxWeightedHaarKernel P X 𝔫 R s V = ℓ.boxWeightedHaar P X 𝔫 R s V := by
  rw [boxWeightedHaarKernel, Kernel.withDensity_apply _ (measurable_boxWeight_glue H),
    Kernel.const_apply, boxWeightedHaar]

theorem coe_boxWeightedHaarKernel [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    ⇑(ℓ.boxWeightedHaarKernel P X 𝔫 R s) = ℓ.boxWeightedHaar P X 𝔫 R s :=
  funext (boxWeightedHaarKernel_apply H)

instance [NeZero N] : IsFiniteKernel (ℓ.boxWeightedHaarKernel P X 𝔫 R s) :=
  Kernel.isFiniteKernel_withDensity_of_bounded _ ENNReal.one_ne_top fun _ _ ↦
    ENNReal.ofReal_le_one.2 (boxWeight_mem_Icc _).2

/-- **`w^r_X · boxHaar` is measurable in the outer field**, under `IsBoxWeightMeasurable`. -/
theorem measurable_boxWeightedHaar [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    Measurable (ℓ.boxWeightedHaar P X 𝔫 R s) :=
  coe_boxWeightedHaarKernel H ▸ (ℓ.boxWeightedHaarKernel P X 𝔫 R s).measurable

/-- `𝒩^r_X` is a Borel function of the outer field. -/
theorem measurable_boxNormaliser [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    Measurable (ℓ.boxNormaliser P X 𝔫 R s) :=
  (Measure.measurable_coe MeasurableSet.univ).comp (measurable_boxWeightedHaar H)

/-- **`𝒩^r_X` is the integral of `w^r_X`** (Core, `def:box-weight`(ii)), as a real number. -/
theorem toReal_boxNormaliser [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (V : GField G (C.cellNum n)) :
    (ℓ.boxNormaliser P X 𝔫 R s V).toReal =
      ∫ v, ℓ.boxWeight P X 𝔫 R s (GField.glue _ v V) ∂ℓ.boxHaar P X G R := by
  rw [boxNormaliser_eq_lintegral]
  exact (integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ (boxWeight_mem_Icc _).1)
    (measurable_boxWeight_glue_left H V).aestronglyMeasurable).symm

/-- **`ν^r_X` is measurable in the outer field**, under `IsBoxWeightMeasurable`. -/
theorem measurable_boxMeasureAt [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    Measurable (ℓ.boxMeasureAt P X 𝔫 R s) := by
  refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
  simp only [boxMeasureAt, smul_apply, smul_eq_mul]
  exact (measurable_boxNormaliser H).inv.mul
    ((Measure.measurable_coe ht).comp (measurable_boxWeightedHaar H))

variable (ℓ P X 𝔫 R s) in
/-- **`ν^r_X` as a kernel** from the outer field to the values on the bonds with an end in `Λ_X`
(`Kernel.ofFun`): `ν^r_X` where it is measurable in the outer field, as under
`IsBoxWeightMeasurable` (`boxMeasureAtKernel_apply`), and the junk value `0` otherwise. -/
def boxMeasureAtKernel : Kernel (GField G (C.cellNum n)) (ℓ.treatedBoxBonds P X → G.carrier) :=
  Kernel.ofFun (ℓ.boxMeasureAt P X 𝔫 R s)

variable (ℓ P X 𝔫 R s) in
/-- **`ν̄^r_X` as a kernel** (`Kernel.ofFun`): `ν̄^r_X` where it is measurable in the outer field,
as under `IsBoxWeightMeasurable` (`boxMeasureGaugeAtKernel_apply`), and the junk value `0`
otherwise. -/
def boxMeasureGaugeAtKernel :
    Kernel (GField G (C.cellNum n)) (ℓ.treatedBoxBonds P X → G.carrier) :=
  Kernel.ofFun (ℓ.boxMeasureGaugeAt P X 𝔫 R s)

instance : IsFiniteKernel (ℓ.boxMeasureAtKernel P X 𝔫 R s) :=
  Kernel.isFiniteKernel_ofFun ENNReal.one_ne_top boxMeasureAt_apply_univ_le_one

instance : IsFiniteKernel (ℓ.boxMeasureGaugeAtKernel P X 𝔫 R s) :=
  Kernel.isFiniteKernel_ofFun ENNReal.one_ne_top boxMeasureGaugeAt_apply_univ_le_one

/-- **`ν̄^r_X` is measurable in the outer field**, under `IsBoxWeightMeasurable`: it is the average
of the kernel `ν^r_X` over the gauge transformations (`Kernel.smulAverage`). -/
theorem measurable_boxMeasureGaugeAt [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    Measurable (ℓ.boxMeasureGaugeAt P X 𝔫 R s) := by
  convert ((ℓ.boxMeasureAtKernel P X 𝔫 R s).smulAverage (ℓ.boxGaugeHaar P X G)).measurable
    using 1
  ext1 V
  rw [Kernel.smulAverage_apply, boxMeasureAtKernel, Kernel.coe_ofFun (measurable_boxMeasureAt H),
    boxMeasureGaugeAt]

theorem coe_boxMeasureAtKernel [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    ⇑(ℓ.boxMeasureAtKernel P X 𝔫 R s) = ℓ.boxMeasureAt P X 𝔫 R s :=
  Kernel.coe_ofFun (measurable_boxMeasureAt H)

/-- Under `IsBoxWeightMeasurable`, the kernel `boxMeasureAtKernel` is `ν^r_X`. -/
theorem boxMeasureAtKernel_apply [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureAtKernel P X 𝔫 R s V = ℓ.boxMeasureAt P X 𝔫 R s V := by
  rw [coe_boxMeasureAtKernel H]

theorem coe_boxMeasureGaugeAtKernel [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    ⇑(ℓ.boxMeasureGaugeAtKernel P X 𝔫 R s) = ℓ.boxMeasureGaugeAt P X 𝔫 R s :=
  Kernel.coe_ofFun (measurable_boxMeasureGaugeAt H)

/-- Under `IsBoxWeightMeasurable`, the kernel `boxMeasureGaugeAtKernel` is `ν̄^r_X`. -/
theorem boxMeasureGaugeAtKernel_apply [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureGaugeAtKernel P X 𝔫 R s V = ℓ.boxMeasureGaugeAt P X 𝔫 R s V := by
  rw [coe_boxMeasureGaugeAtKernel H]

/-- **Under `IsBoxWeightMeasurable`, `ν̄^r_X` is the average of `ν^r_X` over the gauge
transformations**, as kernels (Core, `def:box-weight`(iii)). -/
theorem boxMeasureGaugeAtKernel_eq_smulAverage [NeZero N]
    (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    ℓ.boxMeasureGaugeAtKernel P X 𝔫 R s =
      (ℓ.boxMeasureAtKernel P X 𝔫 R s).smulAverage (ℓ.boxGaugeHaar P X G) := by
  ext1 V
  rw [Kernel.smulAverage_apply, boxMeasureAtKernel_apply H, boxMeasureGaugeAtKernel_apply H,
    boxMeasureGaugeAt]

/-- **The kernel `ν^r_X` is a probability measure** at an outer field where `𝒩^r_X ≠ 0` (Core,
`lem:r-normalisation`(i)), under `IsBoxWeightMeasurable`. -/
theorem boxMeasureAtKernel_apply_univ [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    {V : GField G (C.cellNum n)} (hV : ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    ℓ.boxMeasureAtKernel P X 𝔫 R s V Set.univ = 1 := by
  rw [boxMeasureAtKernel_apply H]
  exact (isProbabilityMeasure_boxMeasureAt hV).measure_univ

/-- **The kernel `ν^r_X` is almost surely a probability measure** where `𝒩^r_X ≠ 0` almost
surely (Core, `lem:r-normalisation`(i)), along any map `f` to the outer fields, under
`IsBoxWeightMeasurable`. -/
theorem ae_boxMeasureAtKernel_apply_univ [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → GField G (C.cellNum n)}
    (hN : ∀ᵐ x ∂μ, ℓ.boxNormaliser P X 𝔫 R s (f x) ≠ 0) :
    ∀ᵐ x ∂μ, ℓ.boxMeasureAtKernel P X 𝔫 R s (f x) Set.univ = 1 :=
  hN.mono fun _ hx ↦ boxMeasureAtKernel_apply_univ H hx

end Measurability

/-! ### The normalisation (`lem:r-normalisation`) -/

section Normalisation

variable {ℓ} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
  {R : SignedPerm (Fin 4)} {s : ℝ} {τ : Measure (GField G (C.cellNum n))}

/-- **`𝐑'^r_X` keeps the integral of a function which does not read the field on the bonds with an
end in `Λ_X`** (Core, `lem:r-normalisation`(ii), at the orientation `r`), where `𝒩^r_X > 0`
(`τ`-a.e.), for every strongly measurable function `f`. -/
theorem integral_rPrimeAt [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (hN : ∀ᵐ V ∂τ, ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : GField G (C.cellNum n) → E} (hf : StronglyMeasurable f)
    (hfB : ∀ v V, f (GField.glue (ℓ.treatedBoxBonds P X) v V) = f V) :
    ∫ W, f W ∂ℓ.rPrimeAt P X 𝔫 R s τ = ∫ W, f W ∂τ := by
  rw [rPrimeAt, ← coe_boxMeasureAtKernel H]
  exact GField.integral_resample_of_glue _ τ (ae_boxMeasureAtKernel_apply_univ H (f := id) hN) hf
    hfB

/-- **`𝐑'^r_X` keeps the total mass** (Core, `lem:r-normalisation`(ii), `f = 1`, at the
orientation `r`), where `𝒩^r_X > 0` (`τ`-a.e.). -/
theorem rPrimeAt_apply_univ [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (hN : ∀ᵐ V ∂τ, ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    ℓ.rPrimeAt P X 𝔫 R s τ Set.univ = τ Set.univ := by
  rw [rPrimeAt, ← coe_boxMeasureAtKernel H]
  exact GField.resample_apply_univ _ τ (ae_boxMeasureAtKernel_apply_univ H (f := id) hN)

/-- **`𝐑̄'^r_X` and `𝐑'^r_X` give the same integral to a gauge invariant function** (Core,
`lem:r-normalisation`(iii), at the orientation `r`): to every strongly measurable function `f`
invariant under the gauge transformations of the points of `T^{(n)}` in `Λ_X`. -/
theorem integral_rPrimeGaugeAt [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : GField G (C.cellNum n) → E}
    (hf : StronglyMeasurable f)
    (hfA : ∀ u ∈ GaugeTransform.trivialOff (K := G.carrier) (n := C.cellNum n)
      (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n))), ∀ W,
        f (u • W) = f W) :
    ∫ W, f W ∂ℓ.rPrimeGaugeAt P X 𝔫 R s τ = ∫ W, f W ∂ℓ.rPrimeAt P X 𝔫 R s τ := by
  rw [rPrimeGaugeAt, rPrimeAt, ← coe_boxMeasureGaugeAtKernel H,
    boxMeasureGaugeAtKernel_eq_smulAverage H, ← coe_boxMeasureAtKernel H]
  exact GField.integral_resample_smulAverage _ τ (ℓ.boxGaugeHaar P X G)
    ae_boxGaugeHaar_mem_trivialOff containsBondsAt_treatedBoxBonds hf hfA

end Normalisation

end Label

end WilsonLoop

end CoreLean
