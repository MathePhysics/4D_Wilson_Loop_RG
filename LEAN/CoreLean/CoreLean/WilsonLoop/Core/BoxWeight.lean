module

public import CoreLean.WilsonLoop.Core.NormalisedWeight
public import CoreLean.WilsonLoop.Core.OperationFactors
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiDiracOn
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.UniformAverage
public import CoreLean.WilsonLoop.Lattice.Resample
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes
public import Mathlib.Probability.Kernel.WithDensity

@[expose] public section

/-!
# The weight of the box and the operation `𝐑'_X` on a measure

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:normalised-weight`)
integrates out, in a small and old component `X`, the field `V_n` on the bonds with an end in the
box `Λ_X`, and distributes it anew with a weight formed with the action alone.  This file defines
that weight, the measures `ν^r_X`, `ν_X` and `ν̄_X` (`def:box-weight`), the operations `𝐑'_X` and
`𝐑̄'_X` on measures (`eq:r-prime`), and proves their normalisation (`lem:r-normalisation`).

## The definitions of the Core (`def:box-weight`)

Let `X` be small and old, and `V_n` a field on the bonds of `T^{(n)}` in `X`.
* (i) With `V' = V_n (V^r_Λ)⁻¹` on the bonds `b` with an end in `Λ_X`,
  `w^r_X(V_n) = ∏_b χ̄(‖(1/i) log V'(b)‖/(M₀ ε_n)) exp(-A(ζ_X, U_{n,X}(V_n))/g_n²)`, and `0` where
  the logarithm or the configuration is not defined.
* (ii) `ν^r_X` is the probability measure on the fields on the bonds with an end in `Λ_X`, carried
  by the fields equal to `id` on `G_r`, with the density `w^r_X/𝒩^r_X` with respect to the Haar
  measure of the other bonds, `𝒩^r_X` the integral of `w^r_X`; it depends on the field `V^out_n` on
  the bonds of `X` with no end in `Λ_X`.
* (iii) `ν_X = (1/384) ∑_r ν^r_X`, and `ν̄_X` is the image of `ν_X ⊗ Haar(u)` under
  `(V_n, u) ↦ V_n^u`, `u` the gauge transformations of the points of `T^{(n)}` in `Λ_X`.
* (iv) `𝐑'_X τ = ν_X(·; V^out_n) ⊗ τ^out`, `𝐑̄'_X τ = ν̄_X(·; V^out_n) ⊗ τ^out`.

## Main definitions

* `CoreLean.WilsonLoop.Label.treatedBoxBonds`, `Label.boxGaugeTreeAt`, `Label.boxBackgroundAt`:
  the bonds with an end in `Λ_X`, `G_r` and `V^r_Λ`.
* `CoreLean.WilsonLoop.Label.boxWeight`: `w^r_X`.
* `CoreLean.WilsonLoop.Label.boxHaar`: the Haar measure of the fields on the bonds with an end in
  `Λ_X` which equal `1` on `G_r`; `Label.boxWeightedHaar`: the measure `w^r_X · boxHaar`.
* `CoreLean.WilsonLoop.Label.boxNormaliser`, `Label.boxMeasureAt`: `𝒩^r_X` and `ν^r_X`.
* `CoreLean.WilsonLoop.Label.boxMean`, `Label.boxGaugeHaar`, `Label.boxMeanGauge`: `ν_X`, the Haar
  measure of the gauge transformations of the points in `Λ_X`, and `ν̄_X`.
* `CoreLean.WilsonLoop.Label.rPrime`, `Label.rPrimeGauge`: `𝐑'_X` and `𝐑̄'_X`.
* `CoreLean.WilsonLoop.Label.IsBoxWeightMeasurable`, `Label.IsBoxMeanMeasurable`: the hypotheses
  of the measurability of `w^r_X`, `ν^r_X` for one `r`, and of `ν_X` (for every `r`), in the outer
  field (`U_{n,X}` continuous where defined, `V^r_Λ` Borel), with `Label.boxMeanKernel` and
  `Label.boxMeanGaugeKernel`, `ν_X` and `ν̄_X` as kernels, and `Label.boxWeightedHaarKernel`,
  `w^r_X · boxHaar` as a kernel (`Kernel.withDensity`).

## Main statements

* `Label.isProbabilityMeasure_boxMean`, `Label.isProbabilityMeasure_boxMeanGauge`:
  `lem:r-normalisation`(i); its positivity of `𝐑'_X τ` and `𝐑̄'_X τ` holds by construction, these
  being measures.
* `Label.boxNormaliser_eq_lintegral`, `Label.boxNormaliser_ne_top`, `Label.toReal_boxNormaliser`:
  `𝒩^r_X`, the mass of `w^r_X · boxHaar`, is the finite integral of `w^r_X`.
* `Label.boxMean_glue`, `Label.rPrime_congr_outer`, `Label.rPrimeGauge_congr_outer`: `ν_X` reads
  the outer field only off the bonds with an end in `Λ_X`, so that `𝐑'_X τ` and `𝐑̄'_X τ` depend on
  `τ^out` only (`eq:r-prime`).
* The instances `SFinite` and `IsFiniteMeasure` of `𝐑'_X τ` and `𝐑̄'_X τ`, without hypotheses on the
  measurability of `ν_X` (`GField.sFinite_resample`).
* `Label.integral_rPrime`, `Label.rPrime_apply_univ`: `lem:r-normalisation`(ii).
* `Label.integral_rPrimeGauge`: `lem:r-normalisation`(iii).
* `Label.measurable_boxWeight`, `Label.measurable_boxWeightedHaar`, `Label.measurable_boxMeasureAt`,
  `Label.measurable_boxMean`, `Label.measurable_boxMeanGauge`: the weight is a Borel function of
  the field, and the measures are measurable in the outer field, under the named measurability
  hypotheses.

## Implementation notes

* **The fields.**  The measures `τ` are measures on the whole field `V_n` of `T^{(n)}`; the Core's
  `τ^out`, the image under the restriction to the bonds with no end in `Λ_X`, enters through the
  gluing (`GField.resample`): `𝐑'_X τ` draws `V` from `τ`, then the values on the bonds of `Λ_X`
  from `ν_X(·; V)`, and glues.  The measures `ν^r_X(·; V)` read `V` only off these bonds, through
  the field glued from the integration variable and `V`.
* **Pointwise measures.**  `ν^r_X`, `ν_X` and `ν̄_X` are measures for each outer field, defined
  without hypotheses: `ν^r_X = (𝒩^r_X)⁻¹ • w^r_X · Haar`, which is a probability measure where
  `𝒩^r_X > 0` and `0` where `𝒩^r_X = 0` (`w^r_X ≤ 1`, so `𝒩^r_X ≤ 1`).  They are measurable in the
  outer field, hence kernels, under the hypotheses of the measurability of `U_{n,X}` and of
  `V^r_Λ` (`Label.IsBoxWeightMeasurable` for one `r`, `Label.IsBoxMeanMeasurable` for all): the
  statements which integrate against `𝐑'_X τ` take them, as the measurability of the factors of
  the operation does (`Label.IsBoxMeasurable`).  `𝐑'_X τ` is the junk value `0` if `ν_X` is not
  measurable (`GField.resample`).
* **The zero convention.**  `w^r_X = 0` where `‖V'(b) - 1‖ ≥ 1` for a bond `b` (the series of the
  logarithm, `bondLog`, does not converge) or where `U_{n,X}(V_n)` is not defined
  (`IsFreeDefined`).  The Core's logarithm (`def:logarithm`) is defined except where `V'(b)` has
  an eigenvalue in `(-∞, 0]`; for unitary `V'(b)` with `‖V'(b) - 1‖ ≥ 1`,
  `‖(1/i) log V'(b)‖ ≥ π/3`, so the two conventions give the same weight when
  `(1 + κ_s) M₀ ε_n ≤ π/3`, as in the Core's regime.  The Core defines `w^r_X` only where
  `χ_{n,Λ}` does not vanish.  There the existence of `V^r_Λ` is given by `prop:box-background`
  only under its further hypotheses (`χ_n ≠ 0` on `X ∩ Ω_n^{∼4}`, `ε_n` small), and where `V^r_Λ`
  is missing the Core's clause on the logarithm gives `w^r_X = 0`.  Where `V^r_Λ` is not defined
  here (`CubeTestParams.HasBoxBackground` fails), `boxBackground` is its junk value `V_n`, so that
  `V' = 1`, the cut-off is `1` and the weight here is `exp(-A(ζ_X, U_{n,X}(V_n))/g_n²)`, not `0`.
  This is harmless: the operation `𝐑_X` never reads the weight there, since its factor `φ_Λ`
  vanishes.  The domain of `V^r_Λ` here contains the Core's (ledger #703); the two coincide once
  the converse inclusion is proved, and until then `φ_Λ` may be nonzero where the Core's is `0`
  (ledger #704).
* **The parameters.**  The isometry `r` is a signed permutation `R` of the axes, so the mean over
  `r` is the uniform average over `SignedPerm (Fin 4)`, which has `384 = 2⁴ 4!` elements
  (`card_signedPerm`); the number `s` of the critical set of `V^r_Λ`
  is a parameter (the Core's `c₉ M⁻¹⁰`, `prop:box-general`), as in `boxFactor`.
* `ε_n` enters as the real number `(ε_n).toReal`, as in `boxTestFactorAt`.

## References

* Core, `sec:normalised-weight`, `def:box-weight`, `eq:box-weight`, `eq:r-prime`,
  `lem:r-normalisation`, `def:box-background`, `def:soft-test`.
-/

open MeasureTheory ProbabilityTheory Finset

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **There are `384` isometries `r`** of the Core's mean `ν_X = (1/384) ∑_r ν^r_X`: the signed
permutations of the four axes. -/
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

/-- **The weight is defined** at the field `V_n`: `‖V'(b) - 1‖ < 1` on the bonds with an end in
`Λ_X`, `V' = V_n (V^r_Λ)⁻¹` (the logarithm converges), and `U_{n,X}(V_n)` is defined. -/
def IsBoxWeightDefined (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) : Prop :=
  (∀ b ∈ ℓ.treatedBoxBonds P X, bondDeviation V (ℓ.boxBackgroundAt P X 𝔫 R s V) b < 1) ∧
    𝔫.cubeTest.IsFreeDefined 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) V

/-- The cut-off factor `∏_b χ̄(‖(1/i) log V'(b)‖/(M₀ ε_n))` of the weight (Core, `eq:box-weight`),
`V' = V_n (V^r_Λ)⁻¹`, the product over the bonds with an end in `Λ_X`. -/
def boxWeightCutoff (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) : ℝ :=
  ∏ b ∈ ℓ.treatedBoxBonds P X,
    softChiReal 𝔫.κs (‖bondLog V (ℓ.boxBackgroundAt P X 𝔫 R s V) b‖ / (P.M₀ * (𝔫.ε n).toReal))

/-- The weighted action `A(ζ_X, U_{n,X}(V_n))` of the weight (Core, `eq:box-weight`), the real part
of `plaquetteAction` (it is real, `im_plaquetteAction_eq_zero`). -/
def boxWeightAction (V : GField G (C.cellNum n)) : ℝ :=
  (plaquetteAction (ℓ.boxActionWeight X)
    ((𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) V).extend
      1).toConfig).re

open Classical in
/-- **The weight of the box `w^r_X`** (Core, `def:box-weight`(i), `eq:box-weight`):
`∏_b χ̄(‖(1/i) log V'(b)‖/(M₀ ε_n)) exp(-A(ζ_X, U_{n,X}(V_n))/g_n²)` where it is defined
(`IsBoxWeightDefined`), and `0` elsewhere. -/
def boxWeight (R : SignedPerm (Fin 4)) (s : ℝ) (V : GField G (C.cellNum n)) : ℝ :=
  if ℓ.IsBoxWeightDefined P X 𝔫 R s V then
    ℓ.boxWeightCutoff P X 𝔫 R s V * Real.exp (-ℓ.boxWeightAction X 𝔫 V / 𝔫.g n ^ 2)
  else 0

/-- **The hypotheses under which the weight `w^r_X` and the measure `ν^r_X` of the box are Borel**
in the field, for one isometry `r`: `U_{n,X}` is continuous where it is defined
(`IsFreeMinimiserContinuous`, the parent shared with the hypotheses `IsBoxMeasurable` of the factor
of the box), and the background `V^r_Λ` is a Borel function of the field.

The Core leaves the measurability of `V^r_Λ` implicit.  `V^r_Λ` involves no choice: it is the
unique critical small extension equal to `1` on `G_r`, and the junk value `V_n` where there is not
exactly one (`CubeTestParams.boxBackground`).  It is Borel as soon as the critical `s`-small fields
form a closed set (`CubeTestParams.measurable_boxBackground_of_isClosed`), which holds for the
Core's `s = c₉ M^{-10}` by the analyticity of the least action near the fields with regular data
(`lem:data-action`(i)) and is owed (`exists_isFreeDataConstants_isCriticalClosedConstants`,
ledger #669).  At the box of a small and old component the hypotheses hold for every `r`:
`IsSmallOld.isBoxMeanMeasurable` (`Core/TreatedBoxRegion.lean`) derives `IsBoxMeanMeasurable`, and
so this structure (`IsBoxMeanMeasurable.isBoxWeightMeasurable`), from `IsSmallOld` (which gives
`1 ≤ n`), `XZ` shorter than the torus (`Cubes.InShortBox`), numbers `𝔫` in a
`HistoryTests.MinimiserSetting` (which makes `𝔫.cubeTest` the `K.cubeTestParams` of
`prop:free-data` and carries the hypotheses of the sorried
`CubeTestParams.isFreeMinimiserContinuous` on `XZ`), the constant `c₉` of
`IsCriticalClosedConstants` and `0 ≤ s ≤ c₉ M^{-10}`.
`CubeTestParams.IsBoxMinimiserMeasurable` asks for the measurability of
`U^r_0 = U_{n,X}(V^r_Λ)`, which does not give that of `V^r_Λ`. -/
structure IsBoxWeightMeasurable (R : SignedPerm (Fin 4)) (s : ℝ) : Prop extends
    𝔫.cubeTest.IsFreeMinimiserContinuous 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) where
  /-- `V^r_Λ` is a Borel function of the field. -/
  measurable_boxBackground : Measurable (ℓ.boxBackgroundAt P X 𝔫 R s)

/-- **The hypotheses under which the measures `ν_X`, `ν̄_X` of the box are Borel** in the field,
those of `IsBoxWeightMeasurable` for every isometry `r` (`isBoxMeanMeasurable_iff`): `U_{n,X}` is
continuous where it is defined, and the background `V^r_Λ` is a Borel function of the field for
every `r`.  It holds if the critical `s`-small fields form a closed set
(`IsBoxMeanMeasurable.of_isClosed`), which is owed for the Core's `s`
(`exists_isFreeDataConstants_isCriticalClosedConstants`, from `lem:data-action`(i); ledger #669).
At the box of a small and old component it is `IsSmallOld.isBoxMeanMeasurable`
(`Core/TreatedBoxRegion.lean`), from `IsSmallOld` (which gives `1 ≤ n`), `XZ` shorter than the
torus (`Cubes.InShortBox`), numbers `𝔫` in a `HistoryTests.MinimiserSetting` (which makes
`𝔫.cubeTest` the `K.cubeTestParams` of `prop:free-data` and carries the hypotheses of the sorried
`CubeTestParams.isFreeMinimiserContinuous` on `XZ`), the constant `c₉` of
`IsCriticalClosedConstants` and `0 ≤ s ≤ c₉ M^{-10}`. -/
structure IsBoxMeanMeasurable (s : ℝ) : Prop extends
    𝔫.cubeTest.IsFreeMinimiserContinuous 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) where
  /-- `V^r_Λ` is a Borel function of the field, for every isometry `r`. -/
  measurable_boxBackground : ∀ R, Measurable (ℓ.boxBackgroundAt P X 𝔫 R s)

variable {ℓ P X 𝔫}

/-- The hypotheses `IsBoxMeanMeasurable` give `IsBoxWeightMeasurable` at every isometry `r`. -/
theorem IsBoxMeanMeasurable.isBoxWeightMeasurable {s : ℝ} (H : ℓ.IsBoxMeanMeasurable P X 𝔫 s)
    (R : SignedPerm (Fin 4)) : ℓ.IsBoxWeightMeasurable P X 𝔫 R s :=
  ⟨H.toIsFreeMinimiserContinuous, H.measurable_boxBackground R⟩

/-- `IsBoxMeanMeasurable` is `IsBoxWeightMeasurable` at every isometry `r`. -/
theorem isBoxMeanMeasurable_iff {s : ℝ} :
    ℓ.IsBoxMeanMeasurable P X 𝔫 s ↔ ∀ R, ℓ.IsBoxWeightMeasurable P X 𝔫 R s :=
  ⟨fun H ↦ H.isBoxWeightMeasurable, fun H ↦
    ⟨(H 1).toIsFreeMinimiserContinuous, fun R ↦ (H R).measurable_boxBackground⟩⟩

/-- **The hypotheses `IsBoxMeanMeasurable` from the closedness of the critical small fields**
(`CubeTestParams.criticalSmallSet`): `V^r_Λ` is then Borel for every `r`
(`CubeTestParams.measurable_boxBackground_of_isClosed`). -/
theorem IsBoxMeanMeasurable.of_isClosed {s : ℝ}
    (hc : 𝔫.cubeTest.IsFreeMinimiserContinuous 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
    (hcrit : IsClosed (𝔫.cubeTest.criticalSmallSet 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s)) :
    ℓ.IsBoxMeanMeasurable P X 𝔫 s :=
  { hc with
    measurable_boxBackground := fun _ ↦
      CubeTestParams.measurable_boxBackground_of_isClosed _ _ _ _ _ _ _ _ hcrit }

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

/-- **`w^r_X ∈ [0, 1]`.** -/
theorem boxWeight_mem_Icc [NeZero N] (V : GField G (C.cellNum n)) :
    ℓ.boxWeight P X 𝔫 R s V ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold boxWeight
  split_ifs
  · refine unitInterval.mul_mem (boxWeightCutoff_mem_Icc V) ⟨(Real.exp_pos _).le, ?_⟩
    exact Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (boxWeightAction_nonneg V)) (sq_nonneg _))
  · exact ⟨le_rfl, zero_le_one⟩

theorem boxWeight_of_isBoxWeightDefined (h : ℓ.IsBoxWeightDefined P X 𝔫 R s V) :
    ℓ.boxWeight P X 𝔫 R s V =
      ℓ.boxWeightCutoff P X 𝔫 R s V * Real.exp (-ℓ.boxWeightAction X 𝔫 V / 𝔫.g n ^ 2) := by
  classical
  simp [boxWeight, h]

theorem boxWeight_of_not_isBoxWeightDefined (h : ¬ℓ.IsBoxWeightDefined P X 𝔫 R s V) :
    ℓ.boxWeight P X 𝔫 R s V = 0 := by
  classical
  simp [boxWeight, h]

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

/-- **The measure `ν_X`** (Core, `def:box-weight`(iii)) at the outer field `V`: the mean
`(1/384) ∑_r ν^r_X` over the `384` signed permutations `r` of the axes (`card_signedPerm`). -/
def boxMean (s : ℝ) (V : GField G (C.cellNum n)) : Measure (ℓ.treatedBoxBonds P X → G.carrier) :=
  (Fintype.card (SignedPerm (Fin 4)) : ℝ≥0∞)⁻¹ • ∑ R, ℓ.boxMeasureAt P X 𝔫 R s V

/-- **The Haar measure of the gauge transformations of the points of `T^{(n)}` in `Λ_X`** (Core,
`def:box-weight`(iii)): the product of the Haar measures at the points in `Λ_X` and of the Dirac
masses at `1` at the other points. -/
def boxGaugeHaar (G : GaugeGroup N) [CompactSpace G.carrier] :
    Measure (GaugeTransform G.carrier (C.cellNum n)) :=
  (Measure.piDiracOn (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n)))ᶜ 1 (haar G)).map
    GaugeTransform.ofFun

/-- **The measure `ν̄_X`** (Core, `def:box-weight`(iii)) at the outer field `V`: the image of
`ν_X ⊗ Haar(u)` under `(v, u) ↦ u • v`, `u` the gauge transformations of the points in `Λ_X`, that
is the average of `ν_X` over `Haar(u)` (`Measure.smulAverage`). -/
def boxMeanGauge (s : ℝ) (V : GField G (C.cellNum n)) :
    Measure (ℓ.treatedBoxBonds P X → G.carrier) :=
  (ℓ.boxMean P X 𝔫 s V).smulAverage (ℓ.boxGaugeHaar P X G)

/-- **The operation `𝐑'_X` on a measure** (Core, `def:box-weight`(iv), `eq:r-prime`):
`𝐑'_X τ = ν_X(·; V^out_n) ⊗ τ^out`, the field on the bonds with an end in `Λ_X` resampled with the
law `ν_X` (`GField.resample`). -/
def rPrime (s : ℝ) (τ : Measure (GField G (C.cellNum n))) : Measure (GField G (C.cellNum n)) :=
  GField.resample (ℓ.treatedBoxBonds P X) (ℓ.boxMean P X 𝔫 s) τ

/-- **The operation `𝐑̄'_X` on a measure** (Core, `def:box-weight`(iv), `eq:r-prime`):
`𝐑̄'_X τ = ν̄_X(·; V^out_n) ⊗ τ^out`. -/
def rPrimeGauge (s : ℝ) (τ : Measure (GField G (C.cellNum n))) :
    Measure (GField G (C.cellNum n)) :=
  GField.resample (ℓ.treatedBoxBonds P X) (ℓ.boxMeanGauge P X 𝔫 s) τ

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

/-- The total mass of `ν_X` is at most one. -/
theorem boxMean_apply_univ_le_one (V : GField G (C.cellNum n)) :
    ℓ.boxMean P X 𝔫 s V Set.univ ≤ 1 :=
  Measure.inv_card_smul_sum_apply_le _ fun _ ↦ prob_le_one

/-- **`ν_X` is a probability measure where `𝒩^r_X ≠ 0` for all `r`** (Core,
`lem:r-normalisation`(i)). -/
theorem isProbabilityMeasure_boxMean [NeZero N] {V : GField G (C.cellNum n)}
    (h : ∀ R, ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) : IsProbabilityMeasure (ℓ.boxMean P X 𝔫 s V) :=
  ⟨Measure.inv_card_smul_sum_apply_eq _ fun R ↦
    (isProbabilityMeasure_boxMeasureAt (h R)).measure_univ⟩

instance : IsProbabilityMeasure (ℓ.boxGaugeHaar P X G) := by
  unfold boxGaugeHaar
  infer_instance

/-- **`ν̄_X` is a probability measure where `𝒩^r_X ≠ 0` for all `r`** (Core,
`lem:r-normalisation`(i)). -/
theorem isProbabilityMeasure_boxMeanGauge [NeZero N] {V : GField G (C.cellNum n)}
    (h : ∀ R, ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    IsProbabilityMeasure (ℓ.boxMeanGauge P X 𝔫 s V) := by
  have := isProbabilityMeasure_boxMean h
  unfold boxMeanGauge
  infer_instance

/-- The total mass of `ν̄_X` is that of `ν_X`, at most one. -/
theorem boxMeanGauge_apply_univ (V : GField G (C.cellNum n)) :
    ℓ.boxMeanGauge P X 𝔫 s V Set.univ = ℓ.boxMean P X 𝔫 s V Set.univ := by
  rw [boxMeanGauge, Measure.smulAverage_apply_univ, measure_univ (μ := ℓ.boxGaugeHaar P X G),
    mul_one]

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

/-- **`ν_X` reads the outer field only off the bonds with an end in `Λ_X`.** -/
@[simp]
theorem boxMean_glue (v : ℓ.treatedBoxBonds P X → G.carrier) (V : GField G (C.cellNum n)) :
    ℓ.boxMean P X 𝔫 s (GField.glue _ v V) = ℓ.boxMean P X 𝔫 s V := by
  simp only [boxMean, boxMeasureAt_glue]

/-- **`ν̄_X` reads the outer field only off the bonds with an end in `Λ_X`.** -/
@[simp]
theorem boxMeanGauge_glue (v : ℓ.treatedBoxBonds P X → G.carrier)
    (V : GField G (C.cellNum n)) :
    ℓ.boxMeanGauge P X 𝔫 s (GField.glue _ v V) = ℓ.boxMeanGauge P X 𝔫 s V := by
  simp only [boxMeanGauge, boxMean_glue]

/-- **`𝐑'_X τ` depends on `τ` only through `τ^out`** (Core, `eq:r-prime`,
`𝐑'_X τ = ν_X(·; V^out_n) ⊗ τ^out`): two measures with the same law of the field off the bonds
with an end in `Λ_X` (the same image under `GField.restrictCompl`) have the same image. -/
theorem rPrime_congr_outer {τ τ' : Measure (GField G (C.cellNum n))}
    (h : τ.map (GField.restrictCompl (ℓ.treatedBoxBonds P X)) =
      τ'.map (GField.restrictCompl (ℓ.treatedBoxBonds P X))) :
    ℓ.rPrime P X 𝔫 s τ = ℓ.rPrime P X 𝔫 s τ' :=
  GField.resample_congr_outer_of_le ENNReal.one_ne_top (fun _ ↦ boxMean_apply_univ_le_one _)
    boxMean_glue h

/-- **`𝐑̄'_X τ` depends on `τ` only through `τ^out`** (Core, `eq:r-prime`,
`𝐑̄'_X τ = ν̄_X(·; V^out_n) ⊗ τ^out`). -/
theorem rPrimeGauge_congr_outer {τ τ' : Measure (GField G (C.cellNum n))}
    (h : τ.map (GField.restrictCompl (ℓ.treatedBoxBonds P X)) =
      τ'.map (GField.restrictCompl (ℓ.treatedBoxBonds P X))) :
    ℓ.rPrimeGauge P X 𝔫 s τ = ℓ.rPrimeGauge P X 𝔫 s τ' :=
  GField.resample_congr_outer_of_le ENNReal.one_ne_top
    (fun V ↦ (boxMeanGauge_apply_univ V).trans_le (boxMean_apply_univ_le_one V)) boxMeanGauge_glue h

/-- **`𝐑'_X τ` is s-finite** for an s-finite `τ`, the masses of `ν_X` being at most one. -/
instance [SFinite τ] : SFinite (ℓ.rPrime P X 𝔫 s τ) :=
  GField.sFinite_resample ENNReal.one_ne_top fun _ ↦ boxMean_apply_univ_le_one _

/-- **`𝐑̄'_X τ` is s-finite** for an s-finite `τ`. -/
instance [SFinite τ] : SFinite (ℓ.rPrimeGauge P X 𝔫 s τ) :=
  GField.sFinite_resample ENNReal.one_ne_top fun V ↦
    (boxMeanGauge_apply_univ V).trans_le (boxMean_apply_univ_le_one V)

/-- **`𝐑'_X τ` is finite** for a finite `τ`. -/
instance [IsFiniteMeasure τ] : IsFiniteMeasure (ℓ.rPrime P X 𝔫 s τ) :=
  GField.isFiniteMeasure_resample ENNReal.one_ne_top fun _ ↦ boxMean_apply_univ_le_one _

/-- **`𝐑̄'_X τ` is finite** for a finite `τ`. -/
instance [IsFiniteMeasure τ] : IsFiniteMeasure (ℓ.rPrimeGauge P X 𝔫 s τ) :=
  GField.isFiniteMeasure_resample ENNReal.one_ne_top fun V ↦
    (boxMeanGauge_apply_univ V).trans_le (boxMean_apply_univ_le_one V)

/-- Almost every gauge transformation of `boxGaugeHaar` is trivial off the points in `Λ_X`. -/
theorem ae_boxGaugeHaar_mem_trivialOff :
    ∀ᵐ u ∂ℓ.boxGaugeHaar P X G, u ∈ GaugeTransform.trivialOff
      (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n))) := by
  unfold boxGaugeHaar
  refine (ae_map_iff GaugeTransform.measurable_ofFun.aemeasurable
    (GaugeTransform.measurableSet_trivialOff _)).2 ?_
  filter_upwards [Measure.ae_piDiracOn _ 1 (haar G)] with u hu
  exact GaugeTransform.mem_trivialOff.2 fun z hz ↦ hu z hz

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

/-- The set where the weight of the box is defined is measurable. -/
theorem measurableSet_isBoxWeightDefined (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    MeasurableSet {V | ℓ.IsBoxWeightDefined P X 𝔫 R s V} := by
  simp only [IsBoxWeightDefined, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun b ↦ .iInter fun _ ↦ measurableSet_lt
    (measurable_id.bondDeviation H.measurable_boxBackground b) measurable_const).inter
    H.isClosed.measurableSet

/-- The cut-off factor of the weight is a Borel function of the field where the background
`V^r_Λ` is. -/
theorem measurable_boxWeightCutoff (h : Measurable (ℓ.boxBackgroundAt P X 𝔫 R s)) :
    Measurable (ℓ.boxWeightCutoff P X 𝔫 R s) :=
  Finset.measurable_prod _ fun b _ ↦ (continuous_softChiReal _).measurable.comp
    ((measurable_id.bondLog h b).norm.div_const _)

/-- **The weight `w^r_X` of the box is a Borel function of the field**, under
`IsBoxWeightMeasurable`. -/
theorem measurable_boxWeight [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    Measurable (ℓ.boxWeight P X 𝔫 R s) := by
  classical
  set D := {V | 𝔫.cubeTest.IsFreeDefined 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) V}
  have hA : Measurable (D.piecewise (ℓ.boxWeightAction X 𝔫) 0) :=
    (continuousOn_boxWeightAction H.toIsFreeMinimiserContinuous).measurable_piecewise
      continuousOn_const H.isClosed.measurableSet
  have : ℓ.boxWeight P X 𝔫 R s = {V | ℓ.IsBoxWeightDefined P X 𝔫 R s V}.piecewise
      (fun V ↦ ℓ.boxWeightCutoff P X 𝔫 R s V *
        Real.exp (-D.piecewise (ℓ.boxWeightAction X 𝔫) 0 V / 𝔫.g n ^ 2)) 0 := by
    funext V
    by_cases hV : ℓ.IsBoxWeightDefined P X 𝔫 R s V
    · rw [Set.piecewise_eq_of_mem _ _ _ hV, Set.piecewise_eq_of_mem _ _ _ hV.2,
        boxWeight_of_isBoxWeightDefined hV]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hV, boxWeight_of_not_isBoxWeightDefined hV,
        Pi.zero_apply]
  rw [this]
  exact ((measurable_boxWeightCutoff H.measurable_boxBackground).mul
    (Real.measurable_exp.comp (hA.neg.div_const _))).piecewise
    (measurableSet_isBoxWeightDefined H) measurable_const

/-- The weight of the field glued from the values `v` on the bonds with an end in `Λ_X` and the
outer field `V` is a Borel function of the pair `(V, v)`. -/
theorem measurable_boxWeight_glue [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    Measurable fun p : GField G (C.cellNum n) × (ℓ.treatedBoxBonds P X → G.carrier) ↦
      ENNReal.ofReal (ℓ.boxWeight P X 𝔫 R s (GField.glue _ p.2 p.1)) :=
  ENNReal.measurable_ofReal.comp ((measurable_boxWeight H).comp
    ((GField.measurable_glue _).comp measurable_swap))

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
    ((measurable_boxWeight H).comp (GField.measurable_glue_left V)).aestronglyMeasurable).symm

/-- **`ν^r_X` is measurable in the outer field**, under `IsBoxWeightMeasurable`. -/
theorem measurable_boxMeasureAt [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    Measurable (ℓ.boxMeasureAt P X 𝔫 R s) := by
  refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
  simp only [boxMeasureAt, smul_apply, smul_eq_mul]
  exact (measurable_boxNormaliser H).inv.mul
    ((Measure.measurable_coe ht).comp (measurable_boxWeightedHaar H))

/-- **`ν_X` is measurable in the outer field**, under `IsBoxMeanMeasurable`. -/
theorem measurable_boxMean [NeZero N] (H : ℓ.IsBoxMeanMeasurable P X 𝔫 s) :
    Measurable (ℓ.boxMean P X 𝔫 s) := by
  refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
  simp only [boxMean, smul_apply, _root_.sum_apply, smul_eq_mul]
  exact measurable_const.mul (Finset.measurable_sum (f := fun R V ↦ ℓ.boxMeasureAt P X 𝔫 R s V t)
    _ fun R _ ↦
    (Measure.measurable_coe ht).comp (measurable_boxMeasureAt (H.isBoxWeightMeasurable R)))

variable (ℓ P X 𝔫 s) in
/-- **`ν_X` as a kernel** from the outer field to the values on the bonds with an end in `Λ_X`
(`Kernel.ofFun`): `ν_X` where it is measurable in the outer field, as under
`IsBoxMeanMeasurable` (`boxMeanKernel_apply`), and the junk value `0` otherwise; its measures have
the total mass at most one. -/
def boxMeanKernel : Kernel (GField G (C.cellNum n)) (ℓ.treatedBoxBonds P X → G.carrier) :=
  Kernel.ofFun (ℓ.boxMean P X 𝔫 s)

theorem coe_boxMeanKernel [NeZero N] (H : ℓ.IsBoxMeanMeasurable P X 𝔫 s) :
    ⇑(ℓ.boxMeanKernel P X 𝔫 s) = ℓ.boxMean P X 𝔫 s :=
  Kernel.coe_ofFun (measurable_boxMean H)

/-- Under `IsBoxMeanMeasurable`, the kernel `boxMeanKernel` is `ν_X`. -/
theorem boxMeanKernel_apply [NeZero N] (H : ℓ.IsBoxMeanMeasurable P X 𝔫 s)
    (V : GField G (C.cellNum n)) : ℓ.boxMeanKernel P X 𝔫 s V = ℓ.boxMean P X 𝔫 s V := by
  rw [coe_boxMeanKernel H]

instance : IsFiniteKernel (ℓ.boxMeanKernel P X 𝔫 s) :=
  Kernel.isFiniteKernel_ofFun ENNReal.one_ne_top boxMean_apply_univ_le_one

/-- **`ν̄_X` is measurable in the outer field**, under `IsBoxMeanMeasurable`: it is the average of
the kernel `ν_X` over the gauge transformations (`Kernel.smulAverage`). -/
theorem measurable_boxMeanGauge [NeZero N] (H : ℓ.IsBoxMeanMeasurable P X 𝔫 s) :
    Measurable (ℓ.boxMeanGauge P X 𝔫 s) := by
  convert ((ℓ.boxMeanKernel P X 𝔫 s).smulAverage (ℓ.boxGaugeHaar P X G)).measurable using 1
  ext1 V
  rw [Kernel.smulAverage_apply, boxMeanKernel_apply H, boxMeanGauge]

variable (ℓ P X 𝔫 s) in
/-- **`ν̄_X` as a kernel** (`Kernel.ofFun`): `ν̄_X` where it is measurable in the outer field, as
under `IsBoxMeanMeasurable` (`boxMeanGaugeKernel_apply`), and the junk value `0` otherwise.  Under
`IsBoxMeanMeasurable` it is the average of `boxMeanKernel` over the Haar measure of the gauge
transformations of the points in `Λ_X` (`boxMeanGaugeKernel_eq_smulAverage`). -/
def boxMeanGaugeKernel : Kernel (GField G (C.cellNum n)) (ℓ.treatedBoxBonds P X → G.carrier) :=
  Kernel.ofFun (ℓ.boxMeanGauge P X 𝔫 s)

theorem coe_boxMeanGaugeKernel [NeZero N] (H : ℓ.IsBoxMeanMeasurable P X 𝔫 s) :
    ⇑(ℓ.boxMeanGaugeKernel P X 𝔫 s) = ℓ.boxMeanGauge P X 𝔫 s :=
  Kernel.coe_ofFun (measurable_boxMeanGauge H)

/-- Under `IsBoxMeanMeasurable`, the kernel `boxMeanGaugeKernel` is `ν̄_X`. -/
theorem boxMeanGaugeKernel_apply [NeZero N] (H : ℓ.IsBoxMeanMeasurable P X 𝔫 s)
    (V : GField G (C.cellNum n)) :
    ℓ.boxMeanGaugeKernel P X 𝔫 s V = ℓ.boxMeanGauge P X 𝔫 s V := by
  rw [coe_boxMeanGaugeKernel H]

/-- **Under `IsBoxMeanMeasurable`, `ν̄_X` is the average of `ν_X` over the gauge
transformations**, as kernels (Core, `def:box-weight`(iii)). -/
theorem boxMeanGaugeKernel_eq_smulAverage [NeZero N] (H : ℓ.IsBoxMeanMeasurable P X 𝔫 s) :
    ℓ.boxMeanGaugeKernel P X 𝔫 s =
      (ℓ.boxMeanKernel P X 𝔫 s).smulAverage (ℓ.boxGaugeHaar P X G) := by
  ext1 V
  rw [Kernel.smulAverage_apply, boxMeanKernel_apply H, boxMeanGaugeKernel_apply H, boxMeanGauge]

instance : IsFiniteKernel (ℓ.boxMeanGaugeKernel P X 𝔫 s) :=
  Kernel.isFiniteKernel_ofFun ENNReal.one_ne_top fun V ↦
    (boxMeanGauge_apply_univ V).trans_le (boxMean_apply_univ_le_one V)

/-- **`ν_X` is almost surely a probability measure** where `𝒩^r_X ≠ 0` for all `r` almost
surely (Core, `lem:r-normalisation`(i)), along any map `f` to the outer fields. -/
theorem ae_boxMean_apply_univ [NeZero N] {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → GField G (C.cellNum n)} (hN : ∀ᵐ x ∂μ, ∀ R, ℓ.boxNormaliser P X 𝔫 R s (f x) ≠ 0) :
    ∀ᵐ x ∂μ, ℓ.boxMean P X 𝔫 s (f x) Set.univ = 1 :=
  hN.mono fun _ hx ↦ (isProbabilityMeasure_boxMean hx).measure_univ

/-- **The kernel `ν_X` is a probability measure** at an outer field where `𝒩^r_X ≠ 0` for all `r`
(Core, `lem:r-normalisation`(i)), under `IsBoxMeanMeasurable`. -/
theorem boxMeanKernel_apply_univ [NeZero N] (H : ℓ.IsBoxMeanMeasurable P X 𝔫 s)
    {V : GField G (C.cellNum n)} (hV : ∀ R, ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    ℓ.boxMeanKernel P X 𝔫 s V Set.univ = 1 := by
  rw [coe_boxMeanKernel H]
  exact (isProbabilityMeasure_boxMean hV).measure_univ

/-- The kernel form of `ae_boxMean_apply_univ`, under `IsBoxMeanMeasurable`. -/
theorem ae_boxMeanKernel_apply_univ [NeZero N] (H : ℓ.IsBoxMeanMeasurable P X 𝔫 s) {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f : α → GField G (C.cellNum n)}
    (hN : ∀ᵐ x ∂μ, ∀ R, ℓ.boxNormaliser P X 𝔫 R s (f x) ≠ 0) :
    ∀ᵐ x ∂μ, ℓ.boxMeanKernel P X 𝔫 s (f x) Set.univ = 1 :=
  hN.mono fun _ hx ↦ boxMeanKernel_apply_univ H hx

end Measurability

/-! ### The normalisation (`lem:r-normalisation`) -/

section Normalisation

variable {ℓ} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
  {s : ℝ} {τ : Measure (GField G (C.cellNum n))}

/-- **`𝐑'_X` keeps the integral of a function which does not read the field on the bonds with an
end in `Λ_X`** (Core, `lem:r-normalisation`(ii)), where `𝒩^r_X > 0` for all `r` (`τ`-a.e.), for
every strongly measurable function `f`. -/
theorem integral_rPrime [NeZero N] (H : ℓ.IsBoxMeanMeasurable P X 𝔫 s)
    (hN : ∀ᵐ V ∂τ, ∀ R, ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : GField G (C.cellNum n) → E} (hf : StronglyMeasurable f)
    (hfB : ∀ v V, f (GField.glue (ℓ.treatedBoxBonds P X) v V) = f V) :
    ∫ W, f W ∂ℓ.rPrime P X 𝔫 s τ = ∫ W, f W ∂τ := by
  rw [rPrime, ← coe_boxMeanKernel H]
  exact GField.integral_resample_of_glue _ τ (ae_boxMeanKernel_apply_univ H (f := id) hN) hf hfB

/-- **`𝐑'_X` keeps the total mass** (Core, `lem:r-normalisation`(ii), `f = 1`), where `𝒩^r_X > 0`
for all `r` (`τ`-a.e.). -/
theorem rPrime_apply_univ [NeZero N] (H : ℓ.IsBoxMeanMeasurable P X 𝔫 s)
    (hN : ∀ᵐ V ∂τ, ∀ R, ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    ℓ.rPrime P X 𝔫 s τ Set.univ = τ Set.univ := by
  rw [rPrime, ← coe_boxMeanKernel H]
  exact GField.resample_apply_univ _ τ (ae_boxMeanKernel_apply_univ H (f := id) hN)

/-- **`𝐑̄'_X` and `𝐑'_X` give the same integral to a gauge invariant function** (Core,
`lem:r-normalisation`(iii)): to every strongly measurable function `f` invariant under the gauge
transformations of the points of `T^{(n)}` in `Λ_X`. -/
theorem integral_rPrimeGauge [NeZero N] (H : ℓ.IsBoxMeanMeasurable P X 𝔫 s)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : GField G (C.cellNum n) → E}
    (hf : StronglyMeasurable f)
    (hfA : ∀ u ∈ GaugeTransform.trivialOff (K := G.carrier) (n := C.cellNum n)
      (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n))), ∀ W,
        f (u • W) = f W) :
    ∫ W, f W ∂ℓ.rPrimeGauge P X 𝔫 s τ = ∫ W, f W ∂ℓ.rPrime P X 𝔫 s τ := by
  rw [rPrimeGauge, rPrime, ← coe_boxMeanGaugeKernel H, boxMeanGaugeKernel_eq_smulAverage H,
    ← coe_boxMeanKernel H]
  exact GField.integral_resample_smulAverage _ τ (ℓ.boxGaugeHaar P X G)
    ae_boxGaugeHaar_mem_trivialOff containsBondsAt_treatedBoxBonds hf hfA

end Normalisation

end Label

end WilsonLoop

end CoreLean
