module

public import CoreLean.RetainedHaarFormula
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace
public import CoreLean.WilsonLoop.Proof.Haar

/-!
# The density of the Haar measure in exponential coordinates — Haar measure, exponential chart

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:haar-density`) writes the normalised
Haar measure `dV` of the gauge group `G` in the exponential coordinates `X ↦ e^{iX}` on the ball
`‖X‖ < log 2` of `𝔤` (operator norm): there is exactly one continuous function `σ` on this ball
with `∫ f(V) dV = ∫ f(e^{iX}) σ(X) dX` for the continuous functions `f` on `G` supported in the
image of the ball, `dX` being the Lebesgue measure of the scalar product of `def:group`; moreover
`σ(X) = σ₀ |det φ(ad_X)|` with `σ₀ = σ(0) > 0` (`eq:haar-density`), and `σ` is even.

Upstream proves this lemma for its copy `RetainedUnit.lieSub hG` of `𝔤` (with the operator norm)
and its Lebesgue measure `RetainedUnit.volG hG`, through the library `HaarChartDensity` of
exponential charts of compact groups (`RetainedUnit.lem_haar_density`,
`RetainedUnit.haarDensity_formula`). This file transports it to the Euclidean space
`GaugeGroup.LieSpace hG` and its Lebesgue measure `volume`.

## Main definitions

* `CoreLean.GaugeGroup.LieSpace.equivLieSub hG`: the identification of `LieSpace hG` with
  upstream's `RetainedUnit.lieSub hG`, a continuous real linear equivalence, which carries
  `volume` to `RetainedUnit.volG hG` (`LieSpace.measurePreserving_equivLieSub`).
* `CoreLean.WilsonLoop.chartBall hG`: the ball `‖X‖ < log 2` of `𝔤` (operator norm).
* `CoreLean.WilsonLoop.haarChart hG`: the exponential chart of `G` as an exponential chart
  `HaarChartDensity.ExpChart` of the library (upstream's `RetainedUnit.expChart`).
* `CoreLean.WilsonLoop.haarDensity hG`, `haarDensityZero hG`: the density `σ` and `σ₀ = σ(0)`.
* `CoreLean.WilsonLoop.chartHaar hG`: the Haar measure read in the chart on the ball, the
  library's `HaarChartDensity.ExpChart.nuL` read on `LieSpace hG` (`map_equivLieSub_chartHaar`).
* `CoreLean.GaugeGroup.LieSpace.isometryHS hG`: `LieSpace hG` is upstream's Euclidean space
  `RetainedUnit.HS hG`, as inner product spaces; `LieSpace.hsOrthonormalBasis hG`: upstream's
  orthonormal basis `RetainedUnit.hsBasis hG` of `𝔤` as an orthonormal basis of `LieSpace hG`.

## Main statements

`lem:haar-density`:
* `integral_eq_setIntegral_haarDensity`: `∫ f dV = ∫_{‖X‖ < log 2} σ(X) f(e^{iX}) dX` for every
  function `f` on `G`, with values in a real Banach space, which vanishes off the image of the
  ball; `setLIntegral_image_chartBall` is the same for functions with values in `[0, ∞]`.
* `continuousOn_haarDensity`, `haarDensity_nonneg`, `haarDensityZero_pos`, `haarDensity_pos`: `σ`
  is continuous on the ball, nonnegative, `σ₀ > 0` and `σ > 0` on the ball;
  `measurable_haarDensity`, `haarDensity_eq_zero_of_notMem`.
* `abs_haarBondConstant_le`: the bound of the constant of a bond.
* `eqOn_haarDensity_of_integral_eq`: the uniqueness of the continuous density.
* `haarDensity_eq_mul_abs_det`: `σ(X) = σ₀ |det φ(ad_X)|` (`eq:haar-density`), where `φ(ad_X)`
  maps `𝔤` to itself (`mapsTo_phiAd`).
* `haarDensity_neg`: `σ` is even.
* `chartHaar_apply`, `chartHaar_eq_withDensity`, `haarDensity_ae_eq_rnDeriv`: `σ` is the density,
  and almost everywhere the Radon–Nikodym derivative, of the Haar measure read in the chart.
* `haarDensity_eq_retainedUnit_haarDensity`: `σ` is upstream's density `RetainedUnit.haarDensity`.
* `setLIntegral_pi_image_chartBall`: the product form of `setLIntegral_image_chartBall`, for the
  gauge fields on a finite set in the exponential chart `LieSpace.expChartAt` centred at a field;
  `haarChart_T_eq`, `haarChart_Lg_apply`: the charts `T`, `Lg` of the library centred at a field
  are `LieSpace.expChartAt`, `LieSpace.logChartAt`.

## Implementation notes

* **The definition of `σ`.** `haarDensity hG` is the density `HaarChartDensity.ExpChart.density`
  of the chart `haarChart hG` for the normalised Haar measure and for the image of `volume` under
  `LieSpace.equivLieSub hG`, read on `LieSpace hG`. On the ball it is the continuous density of
  the lemma; off the ball the Core does not define `σ`, and it is `0`
  (`haarDensity_eq_zero_of_notMem`), so that `σ` is measurable (`measurable_haarDensity`).
  Taking the image of `volume`, rather than `RetainedUnit.volG hG` (which is the same measure
  when `N ≠ 0`), keeps the definition free of the hypothesis `NeZero N`.
* **Values in a Banach space.** The Core states the identity for continuous `f`; it holds for
  every `f` which vanishes off the image of the ball, the two sides being Bochner integrals, since
  it is an identity of measures (`chartHaar_eq_withDensity`).
* **Analyticity.** `σ` is real analytic on the ball (`analyticAt_haarDensity`,
  `GaugeGroup/HaarDensityAnalytic.lean`).  Not yet stated: the invariance `σ(Ad_u X) = σ(X)`,
  proved upstream (`RetainedUnit.haarDensity_Ad`), whose transport needs the adjoint action on
  `LieSpace hG`, and the explicit holomorphic extension of `σ` to `𝔤^c` near `0` of
  `lem:haar-density` (upstream's `RetainedUnit.haarDensity_holomorphic`), which needs the
  complexification of `𝔤`.

## References

* Core, `def:group`, `lem:logarithm`(i), `lem:haar-density`, `eq:haar-density`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology

open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open GaugeGroup

/-! ### `𝔤` as upstream's subspace `RetainedUnit.lieSub` -/

namespace GaugeGroup.LieSpace

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **`𝔤` as upstream's subspace `RetainedUnit.lieSub hG` of `M_N(ℂ)`**: `X ↦ val X`, a
continuous real linear equivalence from the Euclidean space `LieSpace hG` (Hilbert–Schmidt norm)
to `↥(RetainedUnit.lieSub hG)` (operator norm).  It is `LieSpace.equivLieSubmodule`, since
`RetainedUnit.lieSub hG = G.lieSubmodule hG` by definition (`RetainedUnit.lieSub_eq_lieSubmodule`).
-/
def equivLieSub : LieSpace hG ≃L[ℝ] RetainedUnit.lieSub hG :=
  (equivLieSubmodule hG).toContinuousLinearEquiv

variable {hG}

@[simp]
theorem coe_equivLieSub_apply (X : LieSpace hG) : (equivLieSub hG X : Mat) = val X := rfl

@[simp]
theorem val_equivLieSub_symm_apply (A : RetainedUnit.lieSub hG) :
    val ((equivLieSub hG).symm A) = A :=
  rfl

/-- The operator norm of `equivLieSub X` is that of `val X`. -/
@[simp]
theorem norm_equivLieSub_apply (X : LieSpace hG) : ‖equivLieSub hG X‖ = ‖val X‖ := rfl

/-- The preimage of the operator-norm ball of radius `r` is the set `‖val X‖ < r`. -/
theorem preimage_equivLieSub_ball (r : ℝ) :
    equivLieSub hG ⁻¹' ball 0 r = {X | ‖val X‖ < r} := by
  ext X
  simp

/-- Upstream's chart `RetainedUnit.chartG` is the exponential chart `expChart`. -/
@[simp]
theorem chartG_equivLieSub (X : LieSpace hG) :
    RetainedUnit.chartG hG (equivLieSub hG X) = expChart X :=
  Subtype.ext (Units.ext (by simp [RetainedUnit.chartG_val]))

/-- `equivLieSub` is a measurable embedding (a homeomorphism of Borel spaces). -/
theorem measurableEmbedding_equivLieSub : MeasurableEmbedding (equivLieSub hG) :=
  (equivLieSub hG).toHomeomorph.measurableEmbedding

/-- The preimage of upstream's ball `RetainedUnit.ballL hG` is the ball `‖val X‖ < log 2`. -/
theorem preimage_equivLieSub_ballL :
    equivLieSub hG ⁻¹' RetainedUnit.ballL hG = {X | ‖val X‖ < Real.log 2} :=
  rfl

/-- Upstream's scalar product `RetainedUnit.hsInner` is the scalar product `traceForm` of
`def:group`(ii). -/
theorem _root_.CoreLean.RetainedUnit.hsInner_eq_traceForm (X Y : Mat) :
    RetainedUnit.hsInner X Y = traceForm N X Y := by
  rw [RetainedUnit.hsInner, traceForm_apply, ntr, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, div_eq_inv_mul]

variable (hG) in
/-- **`LieSpace hG` is upstream's Euclidean space `RetainedUnit.HS hG`**: `equivLieSub` is an
isometry for the scalar products `Re tr X^* Y` of `def:group`(ii) of both. -/
def isometryHS [NeZero N] : LieSpace hG ≃ₗᵢ[ℝ] RetainedUnit.HS hG :=
  LinearEquiv.isometryOfInner
    ((equivLieSub hG).toLinearEquiv : LieSpace hG ≃ₗ[ℝ] RetainedUnit.HS hG) fun X Y ↦
      RetainedUnit.hsInner_eq_traceForm (val X) (val Y)

@[simp]
theorem val_isometryHS_apply [NeZero N] (X : LieSpace hG) :
    RetainedUnit.HS.val hG (isometryHS hG X) = val X :=
  rfl

variable (hG) in
/-- **Upstream's orthonormal basis of `𝔤` as an orthonormal basis of `LieSpace hG`**: the image of
`stdOrthonormalBasis ℝ (RetainedUnit.HS hG)` under `isometryHS⁻¹`, whose vectors are the matrices
of upstream's `RetainedUnit.hsBasis hG` (`val_hsOrthonormalBasis`). -/
def hsOrthonormalBasis [NeZero N] :
    OrthonormalBasis (Fin (Module.finrank ℝ (RetainedUnit.HS hG))) ℝ (LieSpace hG) :=
  (stdOrthonormalBasis ℝ (RetainedUnit.HS hG)).map (isometryHS hG).symm

/-- The vectors of `hsOrthonormalBasis` are those of upstream's `RetainedUnit.hsBasis`. -/
@[simp]
theorem val_hsOrthonormalBasis [NeZero N] (i : Fin (Module.finrank ℝ (RetainedUnit.HS hG))) :
    val (hsOrthonormalBasis hG i) = (RetainedUnit.hsBasis hG i : Mat) :=
  rfl

/-- **`equivLieSub` carries the Lebesgue measure of `LieSpace hG` to upstream's Lebesgue measure
`RetainedUnit.volG hG` of `𝔤`**: `volG` is the additive Haar measure of upstream's basis
`RetainedUnit.hsBasis hG`, the image under `equivLieSub` of the orthonormal basis
`hsOrthonormalBasis hG` of `LieSpace hG`, whose additive Haar measure is `volume`. -/
theorem measurePreserving_equivLieSub [NeZero N] :
    MeasurePreserving (equivLieSub hG) volume (RetainedUnit.volG hG) := by
  refine ⟨(equivLieSub hG).continuous.measurable, ?_⟩
  rw [← (hsOrthonormalBasis hG).addHaar_eq_volume, Module.Basis.map_addHaar, RetainedUnit.volG]
  exact congrArg Module.Basis.addHaar (Module.Basis.eq_of_apply_eq fun i ↦ rfl)

end GaugeGroup.LieSpace

namespace WilsonLoop

open LieSpace

/-! ### The density of the Haar measure (`lem:haar-density`) -/

section HaarDensity

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The ball `‖X‖ < log 2` of `𝔤`** (operator norm), on which the exponential chart is injective
(Core, `lem:haar-density`, `lem:logarithm`(i)). -/
def chartBall : Set (LieSpace hG) := {X | ‖LieSpace.val X‖ < Real.log 2}

theorem mem_chartBall {X : LieSpace hG} : X ∈ chartBall hG ↔ ‖LieSpace.val X‖ < Real.log 2 :=
  Iff.rfl

theorem isOpen_chartBall : IsOpen (chartBall hG) :=
  isOpen_lt (continuous_norm.comp continuous_val) continuous_const

theorem measurableSet_chartBall : MeasurableSet (chartBall hG) :=
  (isOpen_chartBall hG).measurableSet

theorem zero_mem_chartBall : (0 : LieSpace hG) ∈ chartBall hG := by
  simp [mem_chartBall, Real.log_pos one_lt_two]

theorem neg_mem_chartBall {X : LieSpace hG} (hX : X ∈ chartBall hG) : -X ∈ chartBall hG := by
  simpa [mem_chartBall] using hX

variable {hG} in
/-- The ball `‖X‖ < log 2` lies in the ball `‖X‖ < π`, on which the exponential chart is
injective (`log 2 < π`). -/
theorem norm_val_lt_pi_of_mem_chartBall {X : LieSpace hG} (hX : X ∈ chartBall hG) :
    ‖LieSpace.val X‖ < Real.pi :=
  hX.trans ((Real.log_two_lt_d9.trans_le (by norm_num)).trans Real.pi_gt_three)

/-- The ball `‖X‖ < log 2` lies in the ball `‖X‖ < π`. -/
theorem chartBall_subset : chartBall hG ⊆ {X | ‖LieSpace.val X‖ < Real.pi} :=
  fun _ ↦ norm_val_lt_pi_of_mem_chartBall

/-- The exponential chart is injective on the ball `‖X‖ < log 2`. -/
theorem injOn_expChart_chartBall : Set.InjOn LieSpace.expChart (chartBall hG) :=
  LieSpace.injOn_expChart.mono (chartBall_subset hG)

/-- The exponential chart restricted to the ball `‖X‖ < log 2` is a measurable embedding. -/
theorem measurableEmbedding_expChart_chartBall :
    MeasurableEmbedding fun X : chartBall hG ↦ LieSpace.expChart X.1 := by
  have := (isOpen_chartBall hG).polishSpace
  exact (continuous_expChart.comp continuous_subtype_val).measurableEmbedding
    fun X Y h ↦ Subtype.ext (injOn_expChart_chartBall hG X.2 Y.2 h)

variable [CompactSpace G.carrier]

/-- **`φ(ad_X)` maps `𝔤` to itself** for `X` in the ball `‖X‖ < log 2`, with
`φ(z) = (1 - e^{-iz})/(iz)` (Core, `lem:haar-density`; upstream's `RetainedUnit.phiAd_mem_lie`). -/
theorem mapsTo_phiAd {X : LieSpace hG} (hX : X ∈ chartBall hG) :
    Set.MapsTo (RetainedUnit.phiAd (LieSpace.val X)) G.lie G.lie :=
  fun _ hZ ↦ RetainedUnit.phiAd_mem_lie hG G.isClosed_mats (LieSpace.val_mem X) hX hZ

/-- **The exponential chart of `G`** `X ↦ e^{iX}` on the ball `‖X‖ < log 2`, as an exponential
chart `HaarChartDensity.ExpChart` of the compact group `G`, on upstream's copy
`RetainedUnit.lieSub hG` of `𝔤` (operator norm): upstream's `RetainedUnit.expChart`. -/
abbrev haarChart : HaarChartDensity.ExpChart G.carrier (RetainedUnit.lieSub hG) :=
  RetainedUnit.expChart hG G.isClosed_mats

/-- The radius of the chart `haarChart hG` is `log 2`. -/
theorem haarChart_R : (haarChart hG).R = Real.log 2 := rfl

@[simp]
theorem haarChart_phi_equivLieSub (X : LieSpace hG) :
    (haarChart hG).φ (equivLieSub hG X) = LieSpace.expChart X :=
  chartG_equivLieSub X

/-- The ball of the chart `haarChart hG` is `chartBall hG`, read on `LieSpace hG`. -/
theorem preimage_equivLieSub_haarChart_ball :
    equivLieSub hG ⁻¹' ball 0 (haarChart hG).R = chartBall hG :=
  preimage_equivLieSub_ball _

variable {hG} in
/-- The points of the ball `‖X‖ < log 2` lie, read on upstream's copy of `𝔤`, in the ball of the
chart `haarChart hG`. -/
theorem norm_equivLieSub_lt_haarChart_R {X : LieSpace hG} (hX : X ∈ chartBall hG) :
    ‖equivLieSub hG X‖ < (haarChart hG).R :=
  hX

/-- The image of the ball `‖X‖ < log 2` under the exponential chart is that of the chart of the
library. -/
theorem image_expChart_chartBall :
    LieSpace.expChart '' chartBall hG = (haarChart hG).φ '' ball 0 (haarChart hG).R := by
  rw [← (equivLieSub hG).surjective.image_preimage (ball 0 _), image_image,
    preimage_equivLieSub_haarChart_ball]
  simp only [haarChart_phi_equivLieSub]

/-- The image of the ball `‖X‖ < log 2` under the exponential chart is open in `G`. -/
theorem isOpen_image_expChart_chartBall : IsOpen (LieSpace.expChart '' chartBall hG) := by
  rw [image_expChart_chartBall]
  exact (haarChart hG).isOpen_image

/-- **The density `σ` of the Haar measure in exponential coordinates** (Core,
`lem:haar-density`): the density `HaarChartDensity.ExpChart.density` of the exponential chart
`haarChart hG` for the normalised Haar measure of `G` and the Lebesgue measure of `𝔤` (the image
of `volume` under `equivLieSub`), read on `LieSpace hG`.  On the ball `‖X‖ < log 2` it is the
unique continuous function with `∫ f(V) dV = ∫ f(e^{iX}) σ(X) dX`
(`integral_eq_setIntegral_haarDensity`, `continuousOn_haarDensity`,
`eqOn_haarDensity_of_integral_eq`); off the ball, where the Core does not define `σ`, it is `0`
(`haarDensity_eq_zero_of_notMem`). -/
def haarDensity (X : LieSpace hG) : ℝ :=
  (haarChart hG).density (haar G) ((volume : Measure (LieSpace hG)).map (equivLieSub hG))
    (equivLieSub hG X)

/-- **The number `σ₀ = σ(0)`** (Core, `lem:haar-density`). -/
def haarDensityZero : ℝ := haarDensity hG 0

theorem haarDensityZero_def : haarDensityZero hG = haarDensity hG 0 := rfl

theorem haarDensity_nonneg (X : LieSpace hG) : 0 ≤ haarDensity hG X :=
  (haarChart hG).density_nonneg _ _ _

/-- **`σ` is continuous on the ball `‖X‖ < log 2`** (Core, `lem:haar-density`). -/
theorem continuousOn_haarDensity : ContinuousOn (haarDensity hG) (chartBall hG) := by
  refine ((haarChart hG).continuousOn_density _ _).comp (equivLieSub hG).continuous.continuousOn
    fun X hX ↦ ?_
  rwa [← mem_preimage, preimage_equivLieSub_haarChart_ball]

/-- **`σ` vanishes off the ball `‖X‖ < log 2`**: there the Core does not define `σ`, and the
library's density `HaarChartDensity.ExpChart.density` is `0`. -/
theorem haarDensity_eq_zero_of_notMem {X : LieSpace hG} (hX : X ∉ chartBall hG) :
    haarDensity hG X = 0 :=
  (haarChart hG).density_eq_zero _ _ <| by
    rw [haarChart_R, norm_equivLieSub_apply]
    exact not_lt.1 fun h ↦ hX ((mem_chartBall hG).2 h)

/-- `σ` is measurable, from the library's `HaarChartDensity.ExpChart.measurable_density`. -/
theorem measurable_haarDensity : Measurable (haarDensity hG) :=
  ((haarChart hG).measurable_density _ _).comp (equivLieSub hG).continuous.measurable

/-- **`σ₀ > 0`** (Core, `lem:haar-density`, `eq:haar-density`; `log σ₀` enters the constant of a
step, `eq:step-constant`). -/
theorem haarDensityZero_pos : 0 < haarDensityZero hG := by
  have h := (haarChart hG).density_zero_pos (haar G)
    ((volume : Measure (LieSpace hG)).map (equivLieSub hG))
  rwa [haarDensityZero, haarDensity, map_zero]

/-- **The constant `dim 𝔤 log g + log σ₀` of a bond** (Core, `eq:step-constant`,
`eq:box-denominator`): the logarithm of the factor `g^{dim 𝔤} σ₀` with which the Haar measure of the
field `V(b) = e^{igA(b)} V₀(b)` of a bond is, at `A = 0`, the Lebesgue measure of the variable
`A(b)`. -/
def haarBondConstant (g : ℝ) : ℝ :=
  Module.finrank ℝ (LieSpace hG) * Real.log g + Real.log (haarDensityZero hG)

/-- The exponential of the constant of a bond is the factor `g^{dim 𝔤} σ₀`, for `g > 0`. -/
theorem exp_haarBondConstant {g : ℝ} (hg : 0 < g) :
    Real.exp (haarBondConstant hG g) =
      g ^ Module.finrank ℝ (LieSpace hG) * haarDensityZero hG := by
  rw [haarBondConstant, Real.exp_add, Real.exp_nat_mul, Real.exp_log hg,
    Real.exp_log (haarDensityZero_pos hG)]

/-- **The constant of a bond**, `dim 𝔤 log g + log σ₀`, is at most `(dim 𝔤 + |log σ₀|)
(1 + log g⁻¹)` in absolute value, for `0 < g ≤ 1`. -/
theorem abs_haarBondConstant_le {g : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1) :
    |haarBondConstant hG g| ≤
      (Module.finrank ℝ (LieSpace hG) + |Real.log (haarDensityZero hG)|) *
        (1 + Real.log g⁻¹) := by
  have hlog : 0 ≤ Real.log g⁻¹ := Real.log_nonneg ((one_le_inv₀ hg).2 hg₁)
  rw [haarBondConstant]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, Nat.abs_cast, ← abs_neg (Real.log g), ← Real.log_inv, abs_of_nonneg hlog]
  nlinarith [mul_nonneg (abs_nonneg (Real.log (haarDensityZero hG))) hlog,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ Module.finrank ℝ (LieSpace hG))]

variable {hG} in
/-- **`σ` is positive on the ball `‖X‖ < log 2`** (Core, `lem:haar-density`), from the library's
`HaarChartDensity.ExpChart.density_pos`. -/
theorem haarDensity_pos {X : LieSpace hG} (hX : X ∈ chartBall hG) : 0 < haarDensity hG X :=
  (haarChart hG).density_pos _ _ (norm_equivLieSub_lt_haarChart_R hX)

/-- The density `HaarChartDensity.ExpChart.dens` of the library, in `[0, ∞]`, read on
`LieSpace hG`, is `σ`. -/
@[simp]
theorem dens_equivLieSub (X : LieSpace hG) :
    (haarChart hG).dens (haar G) ((volume : Measure (LieSpace hG)).map (equivLieSub hG))
      (equivLieSub hG X) = ENNReal.ofReal (haarDensity hG X) :=
  rfl

/-- **The change of variables for nonnegative functions** (Core, `lem:haar-density`): for every
`g` on `G` with values in `[0, ∞]`,
`∫⁻_{exp(i B)} g dV = ∫⁻_{B} σ(X) g(e^{iX}) dX` on the ball `B = {‖X‖ < log 2}`. -/
theorem setLIntegral_image_chartBall (g : G.carrier → ℝ≥0∞) :
    ∫⁻ V in LieSpace.expChart '' chartBall hG, g V ∂haar G =
      ∫⁻ X in chartBall hG, ENNReal.ofReal (haarDensity hG X) * g (LieSpace.expChart X) := by
  rw [image_expChart_chartBall,
    (haarChart hG).lintegral_chart _ ((volume : Measure (LieSpace hG)).map (equivLieSub hG)),
    Measure.restrict_map (equivLieSub hG).continuous.measurable measurableSet_ball,
    measurableEmbedding_equivLieSub.lintegral_map, preimage_equivLieSub_haarChart_ball]
  simp only [haarChart_phi_equivLieSub, dens_equivLieSub]

/-! ### The chart of the library `HaarChartDensity` on the gauge fields on a finite set -/

variable {hG} in
/-- **On the image of the ball, the logarithm of the chart `haarChart hG` is `logChart`**, read on
upstream's copy `RetainedUnit.lieSub hG` of `𝔤`. -/
theorem haarChart_log_eq {V : G.carrier} (hV : V ∈ (haarChart hG).U) :
    (haarChart hG).log V = LieSpace.equivLieSub hG (LieSpace.logChart hG V) := by
  obtain ⟨Y, hY, rfl⟩ := (haarChart hG).mem_U_iff.1 hV
  have hY' : ‖LieSpace.val ((LieSpace.equivLieSub hG).symm Y)‖ < Real.pi :=
    norm_val_lt_pi_of_mem_chartBall (by
      rwa [← preimage_equivLieSub_haarChart_ball, Set.mem_preimage,
        ContinuousLinearEquiv.apply_symm_apply, mem_ball_zero_iff])
  rw [(haarChart hG).log_φ Y hY]
  conv_rhs => rw [← (LieSpace.equivLieSub hG).apply_symm_apply Y, haarChart_phi_equivLieSub,
    LieSpace.logChart_expChart hY', ContinuousLinearEquiv.apply_symm_apply]

variable {hG} in
/-- The exponential chart maps the ball `‖X‖ < log 2` into the image `U` of the chart of the
library. -/
theorem expChart_mem_haarChart_U {X : LieSpace hG} (hX : X ∈ chartBall hG) :
    LieSpace.expChart X ∈ (haarChart hG).U := by
  change _ ∈ (haarChart hG).φ '' ball 0 (haarChart hG).R
  rw [← image_expChart_chartBall]
  exact mem_image_of_mem _ hX

variable {hG} in
/-- **The logarithm of the chart of the library centred at `a`** is `logChartAt`, read on upstream's
copy of `𝔤`, at the points `b` where `V(b) a(b)⁻¹` lies in the image of the ball. -/
theorem haarChart_Lg_apply {β : Type*} {a V : β → G.carrier} {b : β}
    (hV : V b * (a b)⁻¹ ∈ (haarChart hG).U) :
    (haarChart hG).Lg a V b = LieSpace.equivLieSub hG (LieSpace.logChartAt hG a V b) :=
  haarChart_log_eq hV

variable {hG} in
/-- **The chart of the library centred at `z` is `expChartAt z`**, read on upstream's copy of `𝔤`.
-/
theorem haarChart_T_eq {β : Type*} (z : β → G.carrier) (X : β → RetainedUnit.lieSub hG) :
    (haarChart hG).T z X = LieSpace.expChartAt z fun b ↦ (LieSpace.equivLieSub hG).symm (X b) := by
  funext b
  rw [HaarChartDensity.ExpChart.T, LieSpace.expChartAt_apply, ← haarChart_phi_equivLieSub,
    ContinuousLinearEquiv.apply_symm_apply]

open LieSpace in
/-- **The Haar measure of the gauge fields on `σ` in the exponential chart centred at `a`**
(Core, `lem:haar-density`, with the product measures): for every Borel `g ≥ 0`,
`∫⁻_{∏_s e^{iB} a(s)} g dV = ∫⁻_B ∏_s haarDensity(X(s)) g(e^{iX} a) dX` on the product `B` of the
balls `‖X‖ < log 2`.  The product form of `setLIntegral_image_chartBall`, from the library's
`HaarChartDensity.ExpChart.lintegral_chartPi`. -/
theorem setLIntegral_pi_image_chartBall {σ : Type*} [Fintype σ] (a : σ → G.carrier)
    {g : (σ → G.carrier) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ v in Set.univ.pi (fun s ↦ (fun X ↦ expChart X * a s) '' chartBall hG), g v
        ∂(Measure.pi fun _ ↦ haar G) =
      ∫⁻ X in Set.univ.pi (fun _ ↦ chartBall hG),
        (∏ s, ENNReal.ofReal (haarDensity hG (X s))) * g (expChartAt a X) := by
  have hset : ∀ s, (fun X ↦ expChart X * a s) '' chartBall hG =
      (fun X ↦ (haarChart hG).φ X * a s) '' ball 0 (haarChart hG).R := fun s ↦ by
    rw [← image_image (· * a s) expChart, image_expChart_chartBall, image_image]
  simp_rw [hset]
  rw [(haarChart hG).lintegral_chartPi (haar G) ((volume : Measure (LieSpace hG)).map
    (equivLieSub hG)) a g hg]
  -- the coordinates on `LieSpace hG`
  have hmp : MeasurePreserving (fun (X : σ → LieSpace hG) s ↦ equivLieSub hG (X s)) volume
      (Measure.pi fun _ ↦ (volume : Measure (LieSpace hG)).map (equivLieSub hG)) := by
    rw [volume_pi]
    exact measurePreserving_pi _ _ fun _ ↦
      (equivLieSub hG).continuous.measurable.measurePreserving _
  have hemb : MeasurableEmbedding fun (X : σ → LieSpace hG) s ↦ equivLieSub hG (X s) :=
    (ContinuousLinearEquiv.piCongrRight fun _ : σ ↦ equivLieSub hG).toHomeomorph.measurableEmbedding
  rw [← hmp.setLIntegral_comp_preimage_emb hemb]
  have hpre : (fun (X : σ → LieSpace hG) s ↦ equivLieSub hG (X s)) ⁻¹'
      Set.univ.pi (fun _ ↦ ball 0 (haarChart hG).R) = Set.univ.pi fun _ ↦ chartBall hG := by
    ext X
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies]
    exact forall_congr' fun s ↦ by rw [← mem_preimage, preimage_equivLieSub_haarChart_ball]
  rw [hpre]
  simp only [dens_equivLieSub, haarChart_phi_equivLieSub]
  rfl

/-- **The Haar measure of `G` read in the exponential chart on the ball `‖X‖ < log 2`**: the
measure `S ↦ |exp(i (S ∩ {‖X‖ < log 2}))|_{Haar}` on `𝔤` (`chartHaar_apply`), the measure
`HaarChartDensity.ExpChart.nuL` of the library for the chart `haarChart hG`, read on
`LieSpace hG`. -/
def chartHaar : Measure (LieSpace hG) :=
  ((haarChart hG).nuL (haar G)).map (equivLieSub hG).symm

/-- `chartHaar` is the library's measure `HaarChartDensity.ExpChart.nuL`, read on `LieSpace hG`. -/
theorem map_equivLieSub_chartHaar :
    (chartHaar hG).map (equivLieSub hG) = (haarChart hG).nuL (haar G) := by
  rw [chartHaar, Measure.map_map (equivLieSub hG).continuous.measurable
    (equivLieSub hG).symm.continuous.measurable]
  simp

omit [CompactSpace G.carrier] in
/-- The image under the exponential chart of a measurable part of the ball is measurable. -/
theorem measurableSet_image_expChart_chartBall_inter {S : Set (LieSpace hG)}
    (hS : MeasurableSet S) : MeasurableSet (LieSpace.expChart '' (chartBall hG ∩ S)) := by
  have h : LieSpace.expChart '' (chartBall hG ∩ S) =
      (fun X : chartBall hG ↦ LieSpace.expChart X.1) '' (Subtype.val ⁻¹' S) := by
    ext V
    constructor
    · rintro ⟨X, ⟨hXB, hXS⟩, rfl⟩
      exact ⟨⟨X, hXB⟩, hXS, rfl⟩
    · rintro ⟨X, hX, rfl⟩
      exact ⟨X.1, ⟨X.2, hX⟩, rfl⟩
  rw [h]
  exact (measurableEmbedding_expChart_chartBall hG).measurableSet_image.2
    (measurable_subtype_coe hS)

/-- **`chartHaar` on a measurable set** `S` is the Haar measure of `exp(i (S ∩ {‖X‖ < log 2}))`. -/
theorem chartHaar_apply {S : Set (LieSpace hG)} (hS : MeasurableSet S) :
    chartHaar hG S = haar G (LieSpace.expChart '' (chartBall hG ∩ S)) := by
  set e := equivLieSub hG
  have hball (Y : LieSpace hG) : e Y ∈ ball 0 (haarChart hG).R ↔ Y ∈ chartBall hG := by
    rw [← mem_preimage, preimage_equivLieSub_haarChart_ball]
  have hS' : MeasurableSet (e.symm ⁻¹' S) := e.symm.continuous.measurable hS
  rw [chartHaar, Measure.map_apply e.symm.continuous.measurable hS, HaarChartDensity.ExpChart.nuL,
    Measure.map_apply measurable_subtype_coe hS', HaarChartDensity.ExpChart.nuS,
    (haarChart hG).chartS_me.comap_apply]
  congr 1
  ext V
  constructor
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨e.symm Y.1, ⟨(hball _).1 (by simp), hY⟩, ?_⟩
    rw [← haarChart_phi_equivLieSub, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  · rintro ⟨X, ⟨hXB, hXS⟩, rfl⟩
    exact ⟨⟨e X, (hball X).2 hXB⟩, by simpa [e] using hXS, haarChart_phi_equivLieSub hG X⟩

/-- The Haar measure pulled back along the chart restricted to the ball `‖X‖ < log 2`, pushed
forward to `𝔤`, is `chartHaar`. -/
theorem map_comap_expChart_chartBall :
    ((haar G).comap fun X : chartBall hG ↦ LieSpace.expChart X.1).map Subtype.val =
      chartHaar hG := by
  ext S hS
  rw [Measure.map_apply measurable_subtype_coe hS,
    (measurableEmbedding_expChart_chartBall hG).comap_apply, chartHaar_apply hG hS]
  congr 1
  ext V
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X.1, ⟨X.2, hX⟩, rfl⟩
  · rintro ⟨X, ⟨hXB, hXS⟩, rfl⟩
    exact ⟨⟨X, hXB⟩, hXS, rfl⟩

/-- **`σ` is the density of the Haar measure in the chart** (Core, `lem:haar-density`):
`chartHaar = σ dX` on the ball `‖X‖ < log 2`. -/
theorem chartHaar_eq_withDensity :
    chartHaar hG =
      (volume.restrict (chartBall hG)).withDensity fun X ↦ ENNReal.ofReal (haarDensity hG X) := by
  ext S hS
  set T := LieSpace.expChart '' (chartBall hG ∩ S)
  have hT : MeasurableSet T := measurableSet_image_expChart_chartBall_inter hG hS
  have hTU : T ⊆ LieSpace.expChart '' chartBall hG := image_mono inter_subset_left
  have hmem : ∀ X ∈ chartBall hG, LieSpace.expChart X ∈ T ↔ X ∈ S := fun X hX ↦
    ⟨fun ⟨Y, hY, hYX⟩ ↦ injOn_expChart_chartBall hG hY.1 hX hYX ▸ hY.2,
      fun hXS ↦ ⟨X, ⟨hX, hXS⟩, rfl⟩⟩
  rw [chartHaar_apply hG hS, withDensity_apply _ hS, ← lintegral_indicator hS]
  calc haar G T = ∫⁻ V in LieSpace.expChart '' chartBall hG, T.indicator 1 V ∂haar G := by
        rw [lintegral_indicator_one hT, Measure.restrict_apply hT, inter_eq_left.2 hTU]
    _ = ∫⁻ X in chartBall hG,
          ENNReal.ofReal (haarDensity hG X) * T.indicator 1 (LieSpace.expChart X) :=
        setLIntegral_image_chartBall hG _
    _ = ∫⁻ X in chartBall hG, S.indicator (fun X ↦ ENNReal.ofReal (haarDensity hG X)) X := by
        refine setLIntegral_congr_fun (measurableSet_chartBall hG) fun X hX ↦ ?_
        by_cases hXS : X ∈ S
        · simp [hXS, (hmem X hX).2 hXS]
        · simp [hXS, mt (hmem X hX).1 hXS]

/-- **`lem:haar-density`, the identity which defines `σ`**: for a function `f` on `G` with values
in a real Banach space which vanishes off the image of the ball `‖X‖ < log 2` of `𝔤` (operator
norm), `∫ f(V) dV = ∫_{‖X‖ < log 2} σ(X) f(e^{iX}) dX`.  The Core states it for continuous `f`
supported in the image of the ball. -/
theorem integral_eq_setIntegral_haarDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G.carrier → E} (hsupp : Function.support f ⊆ LieSpace.expChart '' chartBall hG) :
    ∫ V, f V ∂haar G = ∫ X in chartBall hG, haarDensity hG X • f (LieSpace.expChart X) := by
  have hψ := measurableEmbedding_expChart_chartBall hG
  have hrange : LieSpace.expChart '' chartBall hG =
      range fun X : chartBall hG ↦ LieSpace.expChart X.1 := image_eq_range _ _
  calc ∫ V, f V ∂haar G
      = ∫ V in range fun X : chartBall hG ↦ LieSpace.expChart X.1, f V ∂haar G :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun V hV ↦
          Function.notMem_support.1 fun h ↦ hV (hrange ▸ hsupp h)).symm
    _ = ∫ X, f (LieSpace.expChart X) ∂chartHaar hG := by
        rw [← hψ.map_comap, hψ.integral_map, ← map_comap_expChart_chartBall,
          (MeasurableEmbedding.subtype_coe (measurableSet_chartBall hG)).integral_map]
    _ = ∫ X in chartBall hG, haarDensity hG X • f (LieSpace.expChart X) := by
        rw [chartHaar_eq_withDensity, integral_withDensity_eq_integral_toReal_smul₀
          (measurable_haarDensity hG).ennreal_ofReal.aemeasurable
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        simp only [ENNReal.toReal_ofReal (haarDensity_nonneg hG _)]

/-- **`σ` is the Radon–Nikodym derivative of the Haar measure in the chart**: almost everywhere
on the ball `‖X‖ < log 2`, `σ = d(chartHaar)/dX`. -/
theorem haarDensity_ae_eq_rnDeriv :
    haarDensity hG =ᵐ[volume.restrict (chartBall hG)]
      fun X ↦ ((chartHaar hG).rnDeriv volume X).toReal := by
  have hB := measurableSet_chartBall hG
  rw [chartHaar_eq_withDensity, ← withDensity_indicator hB]
  have h := Measure.rnDeriv_withDensity volume
    ((measurable_haarDensity hG).ennreal_ofReal.indicator hB)
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem hB] with X hX hXB
  rw [hX, indicator_of_mem hXB, ENNReal.toReal_ofReal (haarDensity_nonneg hG X)]

/-- **`lem:haar-density`, uniqueness**: a function `σ'` continuous on the ball `‖X‖ < log 2` with
`∫ f(V) dV = ∫_{‖X‖ < log 2} σ'(X) f(e^{iX}) dX` for the continuous real functions `f` on `G`
supported in the image of the ball is `σ` on the ball. -/
theorem eqOn_haarDensity_of_integral_eq {σ' : LieSpace hG → ℝ}
    (hσ' : ContinuousOn σ' (chartBall hG))
    (h : ∀ f : G.carrier → ℝ, Continuous f → tsupport f ⊆ LieSpace.expChart '' chartBall hG →
      ∫ V, f V ∂haar G = ∫ X in chartBall hG, σ' X * f (LieSpace.expChart X)) :
    EqOn σ' (haarDensity hG) (chartBall hG) := by
  intro X hX
  set e := equivLieSub hG
  have hball (Y : LieSpace hG) : e Y ∈ ball 0 (haarChart hG).R ↔ Y ∈ chartBall hG := by
    rw [← mem_preimage, preimage_equivLieSub_haarChart_ball]
  have hσ'' : ContinuousOn (σ' ∘ e.symm) (ball 0 (haarChart hG).R) :=
    hσ'.comp e.symm.continuous.continuousOn fun Y hY ↦ (hball _).1 (by rwa [e.apply_symm_apply])
  have key := (haarChart hG).density_unique' (haar G) ((volume : Measure (LieSpace hG)).map e)
    hσ'' (fun F hF hFs ↦ ?_) (mem_ball_zero_iff.1 ((hball X).2 hX))
  · rw [haarDensity]
    simpa only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using key
  rw [h F hF (by rwa [image_expChart_chartBall]), measurableEmbedding_equivLieSub.integral_map,
    ← integral_indicator (measurableSet_chartBall hG)]
  refine integral_congr_ae (ae_of_all _ fun Y ↦ ?_)
  by_cases hY : Y ∈ chartBall hG
  · simp [indicator_of_mem hY, indicator_of_mem ((hball Y).2 hY), e, mul_comm]
  · simp [indicator_of_notMem hY, indicator_of_notMem (mt (hball Y).1 hY), e]

/-- **`σ` is even** (Core, `lem:haar-density`): `σ(-X) = σ(X)` on the ball `‖X‖ < log 2`. -/
theorem haarDensity_neg {X : LieSpace hG} (hX : X ∈ chartBall hG) :
    haarDensity hG (-X) = haarDensity hG X := by
  rw [haarDensity, haarDensity, map_neg]
  exact (haarChart hG).density_neg _ _ hX

/-- **`σ` is upstream's density** `RetainedUnit.haarDensity` of `lem:haar-density`, read on
`LieSpace hG`. -/
theorem haarDensity_eq_retainedUnit_haarDensity [NeZero N] (X : LieSpace hG) :
    haarDensity hG X = RetainedUnit.haarDensity hG G.isClosed_mats (equivLieSub hG X) := by
  rw [haarDensity, RetainedUnit.haarDensity, measurePreserving_equivLieSub.map_eq]

/-- **`eq:haar-density`**: `σ(X) = σ₀ |det φ(ad_X)|` on the ball `‖X‖ < log 2`, with
`φ(z) = (1 - e^{-iz})/(iz)`, the determinant being that of the real linear map `φ(ad_X)` of `𝔤`
(which maps `𝔤` to itself, so that `LieSpace.compress` is its restriction) (Core,
`lem:haar-density`). -/
theorem haarDensity_eq_mul_abs_det {X : LieSpace hG} (hX : X ∈ chartBall hG) :
    haarDensity hG X = haarDensityZero hG *
      |LinearMap.det (LieSpace.compress hG
        ((RetainedUnit.phiAd (LieSpace.val X)).toLinearMap.restrictScalars ℝ))| := by
  rcases eq_zero_or_neZero N with rfl | hN
  · have : Subsingleton (LieSpace hG) := ⟨fun X Y ↦ LieSpace.ext (Subsingleton.elim _ _)⟩
    rw [Subsingleton.elim X 0, LinearMap.det_eq_one_of_subsingleton, abs_one, mul_one,
      haarDensityZero]
  obtain ⟨hS, h⟩ := RetainedUnit.haarDensity_formula hG G.isClosed_mats (W := equivLieSub hG X) hX
  have hc : LieSpace.compress hG
      ((RetainedUnit.phiAd (LieSpace.val X)).toLinearMap.restrictScalars ℝ) =
      ((equivLieSub hG).toLinearEquiv.symm : RetainedUnit.lieSub hG →ₗ[ℝ] LieSpace hG) ∘ₗ
        RetainedUnit.restrictLie hG _ hS ∘ₗ
        ((equivLieSub hG).toLinearEquiv.symm.symm : LieSpace hG →ₗ[ℝ] RetainedUnit.lieSub hG) :=
    LinearMap.ext fun Y ↦
      LieSpace.ext (LieSpace.val_compress_of_mapsTo (mapsTo_phiAd hG hX) Y)
  rw [haarDensity_eq_retainedUnit_haarDensity, h, haarDensityZero,
    haarDensity_eq_retainedUnit_haarDensity, map_zero, hc, LinearMap.det_conj]

end HaarDensity

end WilsonLoop

end CoreLean
