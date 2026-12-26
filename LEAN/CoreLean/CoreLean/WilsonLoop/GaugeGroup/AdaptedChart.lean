module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Determinant
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.ChangeOfVariables
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.WithDensityImage
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiSumSplit
public import CoreLean.WilsonLoop.GaugeGroup.HaarDensityIntegral
public import CoreLean.WilsonLoop.GaugeGroup.Polish
public import HaarChartDensity.ChangeOfVariables

/-!
# The Haar measure in coordinates adapted to a map — change of variables, exponential charts

Let `M` be a map from the gauge fields on a finite set `β` to the gauge fields on a finite set `κ`,
and let `β = σ ⊔ κ` (through an equivalence `e : σ ⊕ κ ≃ β`).  Coordinates adapted to `M` are a map
`Ψ(W, B)`, for `W` in a Borel set `𝒲` of gauge fields on `κ` and `B` in a Borel set `𝔅` of functions
on `σ` with values in `𝔤`, such that `M(Ψ(W, B)) = W` and that on `σ` the field `Ψ(W, B)` is the
exponential chart `e^{iB} Ψ(W, 0)`.  The values of `Ψ(W, B)` on `κ` are then determined by the
condition on `M`.  This file proves that in such coordinates the product of the Haar measures
on `β` restricted to the image of `Ψ` is `𝒥(W, B) dB dW`, where

`𝒥(W, B) = ∏_{s ∈ σ} haarDensity(B(s)) / |det ∂_κ M(Ψ(W, B))|`,

`haarDensity` is the density of the Haar measure in exponential coordinates (`lem:haar-density`)
and `∂_κ M(z) = kappaBlock e (D z)` the derivative of `M` at `z` in the values on `κ`, read in the
exponential charts centred at `z` and at `M(z)` (`IsAdaptedChart.integral_smul_eq`).

It is the measure-theoretic part of the proof of `thm:fluctuation-coordinates`(iii) of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`), where `β = 𝖻'`, `κ = 𝖼'` (through the central bonds),
`σ = 𝖻'^*`, `M` is the map to the averages and `Ψ` the coordinates of the fluctuation; the Core's
proof computes the integral "in two steps", exchanging the value on the central bond of `c` for
the average on `c`, then writing the other values in exponential coordinates, and this file is
those two steps for any such `M`.  The Jacobian `𝒥` here is that of the charts; it is neither the
formula `eq:jacobian` nor `eq:central-change` of the Core, and on the lattice its equality with
`fluctJacobian` (`eq:jacobian`) is `chartJacobian_eq_fluctJacobian`
(`Core/FluctuationJacobian.lean`).

## Main definitions

* `CoreLean.WilsonLoop.adaptedMap e M`: the map `Φ(V) = (V|_σ, M(V))`.
* `CoreLean.WilsonLoop.kappaBlock e T`: the block `T ∘ ι_κ` of a linear map on the functions on
  `κ`.
* `CoreLean.WilsonLoop.IsAdaptedChart hG e M 𝒲 𝔅 Ψ D`: `Ψ` is a chart adapted to `M`, with the
  derivative `D` of `M` in exponential charts.
* `CoreLean.WilsonLoop.chartJacobian hG e Ψ D W B`: the Jacobian `𝒥(W, B)`.

## Main statements

* `IsAdaptedChart.injOn`, `IsAdaptedChart.measurableSet_image`: `Ψ` is injective, and its image is
  a Borel set (Lusin–Souslin).
* `IsAdaptedChart.lintegral_eq`: `∫⁻ H dV = ∫⁻_𝒲 ∫⁻_𝔅 H(Ψ(W, B)) 𝒥(W, B) dB dW` for `H ≥ 0`
  vanishing off the image of `Ψ`.
* `IsAdaptedChart.map_withDensity_chartJacobian`: the same as an identity of measures;
  `IsAdaptedChart.isChangeOfVariables`: `Ψ` is a change of variables with the density `𝒥`.
* `IsAdaptedChart.integrableOn_image_iff_integrableOn_chartJacobian_smul`,
  `IsAdaptedChart.integral_image_eq_integral_chartJacobian_smul`: the integrability on the image of
  `Ψ`, and the integral over it, of any function with values in a real normed space, as those of
  `𝒥(W, B) g(Ψ(W, B))` on `𝒲 × 𝔅`;
  `IsAdaptedChart.integral_image_eq_integral_integral_chartJacobian_smul`: the iterated integral,
  for an integrable function.
* `IsAdaptedChart.integral_smul_eq`: `∫ f(M(V)) F(V) dV = ∫_𝒲 f(W) ∫_𝔅 𝒥(W, B) F(Ψ(W, B)) dB dW`
  for a bounded Borel function `f` and an integrable function `F` with values in a real normed
  space, vanishing off the image of `Ψ` (`eq:fluctuation-jacobian`, with the Jacobian of the
  charts); `IsAdaptedChart.integral_eq` is the case of bounded Borel functions `F` with real values.

## Implementation notes

* The proof applies the change of variables of the library `HaarChartDensity` for the map
  `Φ(V) = (V|_σ, M(V))` on the image of `Ψ` (`HaarChartDensity.ExpChart.lintegral_image_chart`,
  in the chart `haarChart hG`, on upstream's copy `RetainedUnit.lieSub hG` of `𝔤`), whose
  derivative in exponential charts is block-triangular with the blocks `id` and `∂_κ M`
  (`LinearMap.det_eq_of_fst_comp_eq_fst`); the image of the Haar measure under `Φ` is then
  written in the coordinates `(W, B)` by the splitting of the product measure
  (`MeasureTheory.measurePreserving_piSumSplit`) and the exponential chart on `σ`
  (`lintegral_pi_haar_eq_setLIntegral_chart`). This follows upstream's multiscale proof
  (`CoreLean.RetainedUnit.CoordFamily.lintegral_image_Phi`, `lintegral_PhiImg`,
  `lintegral_fluctuation`, `map_rho`, `integral_fluctuation`), which it states for any `M` and
  with the coordinates in the Euclidean space `GaugeGroup.LieSpace hG`.
* The derivative `D z` is an argument, with the hypotheses that it is the derivative at `0` of
  `X ↦ log_{M(z)} M(e^{iX} z)` and that the determinant of its block on `κ` is a Borel function of
  `z` on the image of `Ψ` (which makes the Jacobian a Borel function; this holds if `D` is
  continuous on the image, `measurable_det_of_continuousOn`); `𝒥` is defined with it.

## References

* Core, `lem:haar-density`, `thm:fluctuation-coordinates`(iii) and its proof,
  `eq:fluctuation-jacobian`, `eq:jacobian`, `eq:central-change`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter Topology Function

open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean

variable {N : ℕ}

open GaugeGroup

namespace WilsonLoop

/-! ### Charts adapted to a map -/

section AdaptedChart

variable {G : GaugeGroup N} (hG : G.LieInput) {β σ κ : Type*}
  (e : σ ⊕ κ ≃ β)

/-- **The map `Φ(V) = (V|_σ, M(V))`** of the fields on `β ≃ σ ⊕ κ`: the values of `V` on `σ`, and
those of `M(V)` on `κ`.  The proof of `thm:fluctuation-coordinates`(iii) of the Core changes
variables by this map, which on the image of an adapted chart is injective, with the Jacobian
`|det ∂_κ M|` in exponential charts. -/
def adaptedMap {α : Type*} (M : (β → α) → κ → α) (V : β → α) : β → α :=
  (Equiv.piSumSplit e α).symm ((Equiv.piSumSplit e α V).1, M V)

@[simp]
theorem adaptedMap_apply_inl {α : Type*} (M : (β → α) → κ → α) (V : β → α)
    (s : σ) : adaptedMap e M V (e (.inl s)) = V (e (.inl s)) := by
  simp [adaptedMap]

@[simp]
theorem adaptedMap_apply_inr {α : Type*} (M : (β → α) → κ → α) (V : β → α)
    (k : κ) : adaptedMap e M V (e (.inr k)) = M V k := by
  simp [adaptedMap]

/-- `Φ` is continuous where `M` is. -/
theorem continuousAt_adaptedMap {α : Type*} [TopologicalSpace α]
    {M : (β → α) → κ → α} {z : β → α} (hz : ContinuousAt M z) :
    ContinuousAt (adaptedMap e M) z :=
  (Equiv.continuous_piSumSplit_symm e).continuousAt.comp
    ((Equiv.continuous_piSumSplit e).fst.continuousAt.prodMk hz)

/-- **The block of a linear map on the functions on `κ`**: `T ∘ ι_κ`, where `ι_κ` extends the
functions on `κ` by zero to `β ≃ σ ⊕ κ` (`ContinuousLinearMap.piInr`).  For the derivative
`T = D z` of `M` in exponential charts, it is the derivative `∂_κ M(z)` of `M` in the values on
`κ`. -/
def kappaBlock {R F : Type*} [Semiring R] [AddCommMonoid F] [Module R F] [TopologicalSpace F]
    (T : (β → F) →L[R] (κ → F)) : (κ → F) →L[R] (κ → F) :=
  T ∘L ContinuousLinearMap.piInr e R F

@[simp]
theorem kappaBlock_apply {R F : Type*} [Semiring R] [AddCommMonoid F] [Module R F]
    [TopologicalSpace F] (T : (β → F) →L[R] (κ → F)) (f : κ → F) :
    kappaBlock e T f = T (ContinuousLinearMap.piInr e R F f) :=
  rfl

/-- **The Jacobian of an adapted chart** (the form of the proof of
`thm:fluctuation-coordinates`(iii) of the Core):
`𝒥(W, B) = ∏_{s ∈ σ} haarDensity(B(s)) / |det ∂_κ M(Ψ(W, B))|`, with `∂_κ M(z) = kappaBlock e (D z)`
the derivative of `M` in the values on `κ`, read in the exponential charts centred at `Ψ(W, B)` and
at `M(Ψ(W, B))`.  This is neither the formula `eq:jacobian` nor `eq:central-change` of the Core:
on the lattice, its equality with `fluctJacobian` (`eq:jacobian`) is
`chartJacobian_eq_fluctJacobian` (`Core/FluctuationJacobian.lean`). -/
def chartJacobian [CompactSpace G.carrier] [Fintype σ]
    (Ψ : (κ → G.carrier) → (σ → LieSpace hG) → β → G.carrier)
    (D : (β → G.carrier) → (β → LieSpace hG) →L[ℝ] (κ → LieSpace hG))
    (W : κ → G.carrier) (B : σ → LieSpace hG) : ℝ :=
  (∏ s, haarDensity hG (B s)) / |(kappaBlock e (D (Ψ W B))).det|

/-- The Jacobian of an adapted chart is nonnegative. -/
theorem chartJacobian_nonneg [CompactSpace G.carrier] [Fintype σ]
    (Ψ : (κ → G.carrier) → (σ → LieSpace hG) → β → G.carrier)
    (D : (β → G.carrier) → (β → LieSpace hG) →L[ℝ] (κ → LieSpace hG))
    (W : κ → G.carrier) (B : σ → LieSpace hG) : 0 ≤ chartJacobian hG e Ψ D W B :=
  div_nonneg (Finset.prod_nonneg fun _ _ ↦ haarDensity_nonneg hG _) (abs_nonneg _)

/-- **`Ψ` is a chart adapted to `M`**, with the derivative `D` of `M` in exponential charts (the
setting of the proof of `thm:fluctuation-coordinates`(iii) of the Core, for any map `M`):

* `𝒲` is a Borel set of gauge fields on `κ` and `𝔅` a Borel set of functions on `σ` with values
  in the ball `‖X‖ < log 2` of `𝔤`, on which the exponential chart is injective;
* `Ψ` is continuous on `𝒲 × 𝔅`, `M(Ψ(W, B)) = W`, and on `σ` the field `Ψ(W, B)` is
  `e^{iB} Ψ(W, 0)`;
* at the points `z` of the image, `M` is continuous, `D z` is the derivative at `0` of
  `X ↦ log_{M(z)} M(e^{iX} z)`, and its block `∂_κ M(z) = kappaBlock e (D z)` on the functions on
  `κ` is invertible, with a determinant which is a Borel function of `z` on the image (for
  instance if `D` is continuous on the image, `measurable_det_of_continuousOn`). -/
structure IsAdaptedChart (M : (β → G.carrier) → κ → G.carrier)
    (𝒲 : Set (κ → G.carrier)) (𝔅 : Set (σ → LieSpace hG))
    (Ψ : (κ → G.carrier) → (σ → LieSpace hG) → β → G.carrier)
    (D : (β → G.carrier) → (β → LieSpace hG) →L[ℝ] (κ → LieSpace hG)) : Prop where
  /-- `𝒲` is a Borel set. -/
  measurableSet_base : MeasurableSet 𝒲
  /-- `𝔅` is a Borel set. -/
  measurableSet_fiber : MeasurableSet 𝔅
  /-- The values of the functions of `𝔅` lie in the ball `‖X‖ < log 2`. -/
  fiber_subset : 𝔅 ⊆ Set.univ.pi fun _ ↦ chartBall hG
  /-- `Ψ` is continuous on `𝒲 × 𝔅`. -/
  continuousOn : ContinuousOn (uncurry Ψ) (𝒲 ×ˢ 𝔅)
  /-- `M(Ψ(W, B)) = W`. -/
  apply_chart_eq : ∀ W ∈ 𝒲, ∀ B ∈ 𝔅, M (Ψ W B) = W
  /-- On `σ`, `Ψ(W, B) = e^{iB} Ψ(W, 0)`. -/
  apply_inl : ∀ W ∈ 𝒲, ∀ B ∈ 𝔅, ∀ s,
    Ψ W B (e (.inl s)) = LieSpace.expChart (B s) * Ψ W 0 (e (.inl s))
  /-- `M` is continuous at the points of the image. -/
  continuousAt : ∀ W ∈ 𝒲, ∀ B ∈ 𝔅, ContinuousAt M (Ψ W B)
  /-- `D z` is the derivative of `M` at the points `z` of the image in exponential charts. -/
  hasFDerivAt : ∀ W ∈ 𝒲, ∀ B ∈ 𝔅,
    HasFDerivAt (fun X ↦ LieSpace.logChartAt hG (M (Ψ W B)) (M (LieSpace.expChartAt (Ψ W B) X)))
      (D (Ψ W B)) 0
  /-- The determinant of `∂_κ M(z)` is a Borel function of `z` on the image. -/
  measurable_det : Measurable ((uncurry Ψ '' 𝒲 ×ˢ 𝔅).domRestrict fun z ↦ (kappaBlock e (D z)).det)
  /-- `∂_κ M(z)` is invertible at the points of the image. -/
  det_ne_zero : ∀ W ∈ 𝒲, ∀ B ∈ 𝔅, (kappaBlock e (D (Ψ W B))).det ≠ 0

/-- If the derivative `D` is continuous on the image of `Ψ`, the determinant of `∂_κ M` is a Borel
function on the image (the field `IsAdaptedChart.measurable_det`). -/
theorem measurable_det_of_continuousOn [Finite β] [Finite κ]
    {D : (β → G.carrier) → (β → LieSpace hG) →L[ℝ] (κ → LieSpace hG)} {S : Set (β → G.carrier)}
    (hD : ContinuousOn D S) : Measurable (S.domRestrict fun z ↦ (kappaBlock e (D z)).det) := by
  cases nonempty_fintype β; cases nonempty_fintype κ
  refine (continuousOn_iff_continuous_domRestrict.1 ?_).measurable
  exact ContinuousLinearMap.continuous_det.comp_continuousOn (hD.clm_comp continuousOn_const)

/-! ### The derivative of `Φ` in the charts of the library -/

/-- The functions on `β` with values in upstream's copy `RetainedUnit.lieSub hG` of `𝔤`, read as
pairs of functions on `σ` and on `κ` with values in `LieSpace hG`. -/
def liftSplit :
    (β → RetainedUnit.lieSub hG) ≃L[ℝ] (σ → LieSpace hG) × (κ → LieSpace hG) :=
  (ContinuousLinearEquiv.piCongrRight fun _ : β ↦ (LieSpace.equivLieSub hG).symm).trans
    (ContinuousLinearEquiv.piSumSplit e ℝ (LieSpace hG))

private theorem liftSplit_apply_fst (X : β → RetainedUnit.lieSub hG) (s : σ) :
    (liftSplit hG e X).1 s = (LieSpace.equivLieSub hG).symm (X (e (.inl s))) :=
  rfl

private theorem liftSplit_symm_apply_inl (p : (σ → LieSpace hG) × (κ → LieSpace hG)) (s : σ) :
    (liftSplit hG e).symm p (e (.inl s)) = LieSpace.equivLieSub hG (p.1 s) := by
  simp [liftSplit]

private theorem liftSplit_symm_apply_inr (p : (σ → LieSpace hG) × (κ → LieSpace hG)) (k : κ) :
    (liftSplit hG e).symm p (e (.inr k)) = LieSpace.equivLieSub hG (p.2 k) := by
  simp [liftSplit]

/-- The block-triangular map `(x, y) ↦ (x, T(x, y))`. -/
def blockMap (T : (β → LieSpace hG) →L[ℝ] (κ → LieSpace hG)) :
    ((σ → LieSpace hG) × (κ → LieSpace hG)) →L[ℝ] (σ → LieSpace hG) × (κ → LieSpace hG) :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    (T ∘L (ContinuousLinearEquiv.piSumSplit e ℝ (LieSpace hG)).symm.toContinuousLinearMap)

/-- The derivative of `Φ` in the charts of the library, from the derivative `T` of `M`. -/
def chartDeriv (T : (β → LieSpace hG) →L[ℝ] (κ → LieSpace hG)) :
    (β → RetainedUnit.lieSub hG) →L[ℝ] (β → RetainedUnit.lieSub hG) :=
  (liftSplit hG e).symm.toContinuousLinearMap ∘L blockMap hG e T ∘L
    (liftSplit hG e).toContinuousLinearMap

/-- The determinant of the derivative of `Φ` is that of the block of `T` on the functions on
`κ`. -/
private theorem det_chartDeriv [Finite σ] [Finite κ]
    (T : (β → LieSpace hG) →L[ℝ] (κ → LieSpace hG)) :
    (chartDeriv hG e T).det = (kappaBlock e T).det := by
  have h : (chartDeriv hG e T : (β → RetainedUnit.lieSub hG) →ₗ[ℝ] β → RetainedUnit.lieSub hG) =
      ((liftSplit hG e).symm.toLinearEquiv :
          ((σ → LieSpace hG) × (κ → LieSpace hG)) →ₗ[ℝ] β → RetainedUnit.lieSub hG) ∘ₗ
        (blockMap hG e T : ((σ → LieSpace hG) × (κ → LieSpace hG)) →ₗ[ℝ]
          (σ → LieSpace hG) × (κ → LieSpace hG)) ∘ₗ
        ((liftSplit hG e).symm.toLinearEquiv.symm :
          (β → RetainedUnit.lieSub hG) →ₗ[ℝ] (σ → LieSpace hG) × (κ → LieSpace hG)) :=
    rfl
  rw [ContinuousLinearMap.det, h, LinearMap.det_conj, LinearMap.det_eq_of_fst_comp_eq_fst _ rfl,
    kappaBlock, ContinuousLinearMap.piInr_eq]
  rfl

namespace IsAdaptedChart

variable {hG e} {M : (β → G.carrier) → κ → G.carrier}
  {𝒲 : Set (κ → G.carrier)} {𝔅 : Set (σ → LieSpace hG)}
  {Ψ : (κ → G.carrier) → (σ → LieSpace hG) → β → G.carrier}
  {D : (β → G.carrier) → (β → LieSpace hG) →L[ℝ] (κ → LieSpace hG)}
  (hΨ : IsAdaptedChart hG e M 𝒲 𝔅 Ψ D)
include hΨ

/-- **An adapted chart is injective** on `𝒲 × 𝔅`: `W = M(Ψ(W, B))`, and `B` is read off the
values on `σ`, the exponential chart being injective on the ball `‖X‖ < log 2`. -/
theorem injOn : InjOn (uncurry Ψ) (𝒲 ×ˢ 𝔅) := by
  rintro ⟨W, B⟩ ⟨hW, hB⟩ ⟨W', B'⟩ ⟨hW', hB'⟩ h
  simp only [uncurry_apply_pair] at h
  obtain rfl : W = W' := by rw [← hΨ.apply_chart_eq W hW B hB, h, hΨ.apply_chart_eq W' hW' B' hB']
  refine Prod.ext rfl (funext fun s ↦ injOn_expChart_chartBall hG (hΨ.fiber_subset hB s trivial)
    (hΨ.fiber_subset hB' s trivial) (mul_right_cancel (b := Ψ W 0 (e (.inl s))) ?_))
  rw [← hΨ.apply_inl W hW B hB, ← hΨ.apply_inl W hW B' hB', h]

/-- **The image of an adapted chart is a Borel set** (Lusin–Souslin: the image of a Borel set of a
Polish space under a continuous injective map). -/
theorem measurableSet_image [CompactSpace G.carrier] [Countable β] [Countable σ] [Countable κ] :
    MeasurableSet (uncurry Ψ '' 𝒲 ×ˢ 𝔅) :=
  (hΨ.measurableSet_base.prod hΨ.measurableSet_fiber).image_of_continuousOn_injOn hΨ.continuousOn
    hΨ.injOn

/-- The values of the functions of `𝔅` lie in the ball `‖X‖ < π`. -/
theorem norm_val_lt_pi {B : σ → LieSpace hG} (hB : B ∈ 𝔅) (s : σ) :
    ‖LieSpace.val (B s)‖ < Real.pi :=
  norm_val_lt_pi_of_mem_chartBall (hΨ.fiber_subset hB s trivial)

/-- **`Φ(Ψ(W, B)) = (e^{iB} Ψ(W, 0)|_σ, W)`**. -/
theorem adaptedMap_eq {W : κ → G.carrier} (hW : W ∈ 𝒲) {B : σ → LieSpace hG} (hB : B ∈ 𝔅) :
    adaptedMap e M (Ψ W B) = (Equiv.piSumSplit e G.carrier).symm
      (LieSpace.expChartAt (fun s ↦ Ψ W 0 (e (.inl s))) B, W) := by
  rw [adaptedMap, hΨ.apply_chart_eq W hW B hB]
  congr 2
  funext s
  simp [hΨ.apply_inl W hW B hB]

/-- **The points of `Φ(Ψ(𝒲 × 𝔅))`**: the fields `(v, W)` with `W ∈ 𝒲` and `v = e^{iB} Ψ(W, 0)` on
`σ` for some `B ∈ 𝔅`. -/
theorem piSumSplit_symm_mem_image_adaptedMap_iff {v : σ → G.carrier} {W : κ → G.carrier} :
    (Equiv.piSumSplit e G.carrier).symm (v, W) ∈ adaptedMap e M '' (uncurry Ψ '' 𝒲 ×ˢ 𝔅) ↔
      W ∈ 𝒲 ∧ ∃ B ∈ 𝔅, v = LieSpace.expChartAt (fun s ↦ Ψ W 0 (e (.inl s))) B := by
  constructor
  · rintro ⟨_, ⟨⟨W', B'⟩, ⟨hW', hB'⟩, rfl⟩, h⟩
    rw [uncurry_apply_pair, hΨ.adaptedMap_eq hW' hB'] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((Equiv.piSumSplit e _).symm.injective h)
    exact ⟨hW', B', hB', rfl⟩
  · rintro ⟨hW, B, hB, rfl⟩
    exact ⟨Ψ W B, ⟨(W, B), ⟨hW, hB⟩, rfl⟩, hΨ.adaptedMap_eq hW hB⟩

/-- **`Φ` is injective on the image of `Ψ`.** -/
theorem injOn_adaptedMap : InjOn (adaptedMap e M) (uncurry Ψ '' 𝒲 ×ˢ 𝔅) := by
  rintro _ ⟨⟨W, B⟩, ⟨hW, hB⟩, rfl⟩ _ ⟨⟨W', B'⟩, ⟨hW', hB'⟩, rfl⟩ h
  simp only [uncurry_apply_pair] at h ⊢
  rw [hΨ.adaptedMap_eq hW hB, hΨ.adaptedMap_eq hW' hB'] at h
  obtain ⟨h₁, rfl⟩ := Prod.mk.inj ((Equiv.piSumSplit e _).symm.injective h)
  exact congrArg (Ψ W) (LieSpace.injOn_expChartAt _ (fun s _ ↦ hΨ.norm_val_lt_pi hB s)
    (fun s _ ↦ hΨ.norm_val_lt_pi hB' s) h₁)

variable [CompactSpace G.carrier]

/-- **The derivative of `Φ` in the charts of the library** centred at `z = Ψ(W, B)` and at `Φ(z)`:
on `σ` the chart expression of `Φ` is the identity near `0`, and on `κ` it is that of `M`, whose
derivative is `D z`. -/
private theorem hasFDerivAt_chart [Finite β] [Finite σ] [Finite κ] {W : κ → G.carrier}
    (hW : W ∈ 𝒲) {B : σ → LieSpace hG} (hB : B ∈ 𝔅) :
    HasFDerivAt (fun X ↦ (haarChart hG).Lg (adaptedMap e M (Ψ W B))
      (adaptedMap e M ((haarChart hG).T (Ψ W B) X))) (chartDeriv hG e (D (Ψ W B))) 0 := by
  cases nonempty_fintype β; cases nonempty_fintype σ; cases nonempty_fintype κ
  set z := Ψ W B
  set P := liftSplit hG e
  set Q := (ContinuousLinearEquiv.piSumSplit e ℝ (LieSpace hG)).symm
  set F : (β → LieSpace hG) → κ → LieSpace hG :=
    fun Y ↦ LieSpace.logChartAt hG (M z) (M (LieSpace.expChartAt z Y))
  have hQP : ∀ X, Q (P X) = fun b ↦ (LieSpace.equivLieSub hG).symm (X b) := fun X ↦ by
    simp only [Q, P, liftSplit, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  -- the derivative of `X ↦ P⁻¹((P X).1, F(Q(P X)))`
  have hF : HasFDerivAt (fun X ↦ F (Q (P X)))
      (D z ∘L (Q.toContinuousLinearMap ∘L P.toContinuousLinearMap)) 0 := by
    have h := hΨ.hasFDerivAt W hW B hB
    rw [← map_zero (Q.toContinuousLinearMap ∘L P.toContinuousLinearMap)] at h
    exact h.comp (0 : β → RetainedUnit.lieSub hG)
      (Q.toContinuousLinearMap ∘L P.toContinuousLinearMap).hasFDerivAt
  have hg : HasFDerivAt (fun X ↦ P.symm ((P X).1, F (Q (P X)))) (chartDeriv hG e (D z)) 0 :=
    P.symm.hasFDerivAt.comp (0 : β → RetainedUnit.lieSub hG)
      (((ContinuousLinearMap.fst ℝ _ _) ∘L P.toContinuousLinearMap).hasFDerivAt.prodMk hF)
  refine hg.congr_of_eventuallyEq ?_
  -- near `0`, the values on `σ` are in the ball and the values of `M` in the image of the chart
  have h₁ : ∀ᶠ X in 𝓝 (0 : β → RetainedUnit.lieSub hG), ∀ b, ‖X b‖ < (haarChart hG).R :=
    Filter.eventually_all.2 fun b ↦ (continuous_apply b).norm.continuousAt.eventually_lt
      continuousAt_const (by simpa using (haarChart hG).R_pos)
  have hM : ContinuousAt (fun X ↦ M ((haarChart hG).T z X)) 0 :=
    ContinuousAt.comp (by rw [(haarChart hG).T_zero]; exact hΨ.continuousAt W hW B hB)
      ((haarChart hG).continuous_T z).continuousAt
  have h₂ : ∀ᶠ X in 𝓝 (0 : β → RetainedUnit.lieSub hG),
      ∀ k, M ((haarChart hG).T z X) k * (M z k)⁻¹ ∈ (haarChart hG).U :=
    Filter.eventually_all.2 fun k ↦ (((continuous_apply k).continuousAt.comp hM).mul
      continuousAt_const).eventually_mem <| by
        rw [Pi.mul_apply, Function.comp_apply, (haarChart hG).T_zero, mul_inv_cancel]
        exact (haarChart hG).isOpen_image.mem_nhds (haarChart hG).one_mem_U
  filter_upwards [h₁, h₂] with X hX₁ hX₂
  have hX : ∀ b, (LieSpace.equivLieSub hG).symm (X b) ∈ chartBall hG := fun b ↦ by
    rw [← preimage_equivLieSub_haarChart_ball, mem_preimage,
      ContinuousLinearEquiv.apply_symm_apply, mem_ball_zero_iff]
    exact hX₁ b
  funext b
  obtain ⟨i, rfl⟩ := e.surjective b
  rcases i with s | k
  · have hT : (haarChart hG).T z X (e (.inl s)) * (z (e (.inl s)))⁻¹ =
        LieSpace.expChart ((LieSpace.equivLieSub hG).symm (X (e (.inl s)))) := by
      rw [haarChart_T_eq, LieSpace.expChartAt_apply, mul_inv_cancel_right]
    rw [haarChart_Lg_apply (by
        rw [adaptedMap_apply_inl, adaptedMap_apply_inl, hT]
        exact expChart_mem_haarChart_U (hX _)),
      LieSpace.logChartAt_apply, adaptedMap_apply_inl, adaptedMap_apply_inl, hT,
      LieSpace.logChart_expChart (norm_val_lt_pi_of_mem_chartBall (hX _)), liftSplit_symm_apply_inl,
      liftSplit_apply_fst, ContinuousLinearEquiv.apply_symm_apply]
  · rw [haarChart_Lg_apply (by rw [adaptedMap_apply_inr, adaptedMap_apply_inr]; exact hX₂ k),
      LieSpace.logChartAt_apply, adaptedMap_apply_inr, adaptedMap_apply_inr,
      liftSplit_symm_apply_inr, hQP, haarChart_T_eq]
    rfl

omit [CompactSpace G.carrier] in
/-- **`|det ∂_κ M|` is a Borel function on the image of `Ψ`.** -/
theorem measurable_abs_det :
    Measurable ((uncurry Ψ '' 𝒲 ×ˢ 𝔅).domRestrict fun z ↦ |(kappaBlock e (D z)).det|) :=
  continuous_abs.measurable.comp hΨ.measurable_det

/-- **The change of variables by `Φ`** on the image of `Ψ` (the library's
`HaarChartDensity.ExpChart.lintegral_image_chart`): `Φ(Ψ(𝒲 × 𝔅))` is a Borel set and
`∫⁻_{Φ(Ψ(𝒲 × 𝔅))} g dV = ∫⁻_{Ψ(𝒲 × 𝔅)} |det ∂_κ M| g ∘ Φ dV`. -/
private theorem lintegral_image_adaptedMap [Fintype β] [Finite σ] [Finite κ]
    {g : (β → G.carrier) → ℝ≥0∞} (hg : Measurable g) :
    MeasurableSet (adaptedMap e M '' (uncurry Ψ '' 𝒲 ×ˢ 𝔅)) ∧
      ∫⁻ Y in adaptedMap e M '' (uncurry Ψ '' 𝒲 ×ˢ 𝔅), g Y ∂(Measure.pi fun _ ↦ haar G) =
        ∫⁻ z in uncurry Ψ '' 𝒲 ×ˢ 𝔅, (uncurry Ψ '' 𝒲 ×ˢ 𝔅).indicator
          (fun z ↦ ENNReal.ofReal |(kappaBlock e (D z)).det|) z * g (adaptedMap e M z)
          ∂(Measure.pi fun _ ↦ haar G) := by
  classical
  cases nonempty_fintype σ; cases nonempty_fintype κ
  refine (haarChart hG).lintegral_image_chart (adaptedMap e M) (haar G) hΨ.measurableSet_image
    ?_ hΨ.injOn_adaptedMap (fun z ↦ chartDeriv hG e (D z)) ?_ _ ?_ ?_ g hg
  · rintro _ ⟨⟨W, B⟩, ⟨hW, hB⟩, rfl⟩
    exact continuousAt_adaptedMap e (hΨ.continuousAt W hW B hB)
  · rintro _ ⟨⟨W, B⟩, ⟨hW, hB⟩, rfl⟩
    exact hΨ.hasFDerivAt_chart hW hB
  · refine measurable_of_restrict_of_restrict_compl hΨ.measurableSet_image ?_ ?_
    · convert ENNReal.measurable_ofReal.comp hΨ.measurable_abs_det using 1
      exact funext fun z ↦ Set.indicator_of_mem z.2 _
    · convert measurable_const (a := (0 : ℝ≥0∞)) using 1
      exact funext fun z ↦ Set.indicator_of_notMem z.2 _
  · intro z hz
    rw [Set.indicator_of_mem hz, det_chartDeriv]

variable [Fintype β] [Fintype σ] [Fintype κ]

/-- **The integral over `Φ(Ψ(𝒲 × 𝔅))` in the coordinates `(W, B)`**: the product of the Haar
measures on `β` splits into those on `σ` and on `κ` (`measurePreserving_piSumSplit`); `W` runs over
`𝒲`, and for fixed `W` the values on `σ` are `e^{iB} Ψ(W, 0)` with `B ∈ 𝔅`, in which coordinates
the Haar measure is `∏_s haarDensity(B(s)) dB` (`lintegral_pi_haar_eq_setLIntegral_chart`). -/
private theorem lintegral_image_adaptedMap_eq {g : (β → G.carrier) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ Y in adaptedMap e M '' (uncurry Ψ '' 𝒲 ×ˢ 𝔅), g Y ∂(Measure.pi fun _ ↦ haar G) =
      ∫⁻ W in 𝒲, ∫⁻ B in 𝔅, (∏ s, ENNReal.ofReal (haarDensity hG (B s))) *
        g (adaptedMap e M (Ψ W B)) ∂volume ∂(Measure.pi fun _ ↦ haar G) := by
  set S := adaptedMap e M '' (uncurry Ψ '' 𝒲 ×ˢ 𝔅)
  let Sp := MeasurableEquiv.piSumSplit e G.carrier
  have hS : MeasurableSet S := (hΨ.lintegral_image_adaptedMap hg).1
  have hgS : Measurable (S.indicator g) := hg.indicator hS
  rw [← lintegral_indicator hS,
    ← (measurePreserving_piSumSplit e (haar G)).symm.lintegral_comp hgS,
    lintegral_prod_symm (f := fun z ↦ S.indicator g (Sp.symm z))
      (hgS.comp Sp.symm.measurable).aemeasurable,
    ← lintegral_indicator hΨ.measurableSet_base]
  refine lintegral_congr fun W ↦ ?_
  by_cases hW : W ∈ 𝒲
  swap
  · rw [Set.indicator_of_notMem hW]
    refine lintegral_eq_zero_iff (hgS.comp ?_) |>.2 (Filter.Eventually.of_forall fun v ↦ ?_)
    · exact Sp.symm.measurable.comp (measurable_id.prodMk measurable_const)
    exact Set.indicator_of_notMem
      (fun hmem ↦ hW (hΨ.piSumSplit_symm_mem_image_adaptedMap_iff.1 hmem).1) _
  rw [Set.indicator_of_mem hW]
  set a : σ → G.carrier := fun s ↦ Ψ W 0 (e (.inl s))
  have hf : Measurable fun v ↦ S.indicator g (Sp.symm (v, W)) :=
    hgS.comp (Sp.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hsupp : Function.support (fun v ↦ S.indicator g (Sp.symm (v, W))) ⊆
      Set.univ.pi (fun s ↦ (fun X ↦ LieSpace.expChart X * a s) '' chartBall hG) := by
    intro v hv
    have hmem : Sp.symm (v, W) ∈ S := Set.mem_of_indicator_ne_zero hv
    obtain ⟨-, B, hB, rfl⟩ := hΨ.piSumSplit_symm_mem_image_adaptedMap_iff.1 hmem
    exact fun s _ ↦ ⟨B s, hΨ.fiber_subset hB s trivial, rfl⟩
  rw [lintegral_pi_haar_eq_setLIntegral_chart hG a hf hsupp,
    ← inter_eq_left.2 hΨ.fiber_subset,
    ← setLIntegral_indicator hΨ.measurableSet_fiber]
  refine setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_chartBall hG)
    fun B hB ↦ ?_
  by_cases hB𝔅 : B ∈ 𝔅
  · rw [Set.indicator_of_mem hB𝔅, show Sp.symm (LieSpace.expChartAt a B, W) =
      adaptedMap e M (Ψ W B) from (hΨ.adaptedMap_eq hW hB𝔅).symm,
      Set.indicator_of_mem (show adaptedMap e M (Ψ W B) ∈ S from
        mem_image_of_mem _ (mem_image_of_mem (uncurry Ψ) (mk_mem_prod hW hB𝔅)))]
  · rw [Set.indicator_of_notMem hB𝔅, Set.indicator_of_notMem, mul_zero]
    intro hmem
    obtain ⟨-, B', hB', he⟩ := hΨ.piSumSplit_symm_mem_image_adaptedMap_iff.1 hmem
    refine hB𝔅 ?_
    rwa [LieSpace.injOn_expChartAt a (fun s _ ↦ norm_val_lt_pi_of_mem_chartBall (hB s trivial))
      (fun s _ ↦ hΨ.norm_val_lt_pi hB' s) he]

/-- **The Haar measure in adapted coordinates, for nonnegative functions** (Core, the proof of
`thm:fluctuation-coordinates`(iii)): for a Borel function `H ≥ 0` of the gauge fields on `β` which
vanishes off the image of `Ψ`,
`∫⁻ H dV = ∫⁻_𝒲 ∫⁻_𝔅 H(Ψ(W, B)) 𝒥(W, B) dB dW`. -/
theorem lintegral_eq {H : (β → G.carrier) → ℝ≥0∞} (hH : Measurable H)
    (hH0 : ∀ V, V ∉ uncurry Ψ '' 𝒲 ×ˢ 𝔅 → H V = 0) :
    ∫⁻ V, H V ∂(Measure.pi fun _ ↦ haar G) =
      ∫⁻ W in 𝒲, ∫⁻ B in 𝔅, H (Ψ W B) * ENNReal.ofReal (chartJacobian hG e Ψ D W B)
        ∂volume ∂(Measure.pi fun _ ↦ haar G) := by
  classical
  set Img := uncurry Ψ '' 𝒲 ×ˢ 𝔅
  set J : (β → G.carrier) → ℝ := fun z ↦ |(kappaBlock e (D z)).det|
  have hJ : ∀ z ∈ Img, 0 < J z := by
    rintro _ ⟨⟨W, B⟩, ⟨hW, hB⟩, rfl⟩
    exact abs_pos.2 (hΨ.det_ne_zero W hW B hB)
  -- `Φ` restricted to the image of `Ψ` is a measurable embedding
  have : StandardBorelSpace Img := hΨ.measurableSet_image.standardBorel
  have hΦ : MeasurableEmbedding (Img.domRestrict (adaptedMap e M)) := by
    refine Continuous.measurable (continuousOn_iff_continuous_domRestrict.1 fun z hz ↦ ?_)
      |>.measurableEmbedding hΨ.injOn_adaptedMap.injective
    obtain ⟨⟨W, B⟩, ⟨hW, hB⟩, rfl⟩ := hz
    exact (continuousAt_adaptedMap e (hΨ.continuousAt W hW B hB)).continuousWithinAt
  -- the function `g` with `g ∘ Φ = H / |det ∂_κ M|` on the image of `Ψ`
  let h : Img → ℝ≥0∞ := fun z ↦ H z / ENNReal.ofReal (J z)
  have hh : Measurable h := (hH.comp measurable_subtype_coe).div <|
    ENNReal.measurable_ofReal.comp hΨ.measurable_abs_det
  have hg : Measurable (Function.extend (Img.domRestrict (adaptedMap e M)) h 0) :=
    hΦ.measurable_extend hh measurable_const
  have hgΦ : ∀ z (hz : z ∈ Img), Function.extend (Img.domRestrict (adaptedMap e M)) h 0
      (adaptedMap e M z) = H z / ENNReal.ofReal (J z) :=
    fun z hz ↦ hΦ.injective.extend_apply h 0 ⟨z, hz⟩
  calc ∫⁻ V, H V ∂(Measure.pi fun _ ↦ haar G) = ∫⁻ V in Img, H V ∂(Measure.pi fun _ ↦ haar G) :=
        (setLIntegral_eq_of_support_subset fun V hV ↦ by_contra fun hn ↦ hV (hH0 V hn)).symm
    _ = ∫⁻ Y in adaptedMap e M '' Img, Function.extend (Img.domRestrict (adaptedMap e M)) h 0 Y
          ∂(Measure.pi fun _ ↦ haar G) := by
        rw [(hΨ.lintegral_image_adaptedMap hg).2]
        refine setLIntegral_congr_fun hΨ.measurableSet_image fun z hz ↦ ?_
        rw [Set.indicator_of_mem hz, hgΦ z hz, ENNReal.mul_div_cancel
          (ENNReal.ofReal_pos.2 (hJ z hz)).ne' ENNReal.ofReal_ne_top]
    _ = _ := by
        rw [hΨ.lintegral_image_adaptedMap_eq hg]
        refine setLIntegral_congr_fun hΨ.measurableSet_base fun W hW ↦
          setLIntegral_congr_fun hΨ.measurableSet_fiber fun B hB ↦ ?_
        have hz : Ψ W B ∈ Img := mem_image_of_mem (uncurry Ψ) (mk_mem_prod hW hB)
        rw [hgΦ _ hz, chartJacobian, ENNReal.ofReal_div_of_pos (hJ _ hz),
          ENNReal.ofReal_prod_of_nonneg fun s _ ↦ haarDensity_nonneg hG _, div_eq_mul_inv,
          div_eq_mul_inv]
        ring

omit [Fintype β] in
/-- **The Jacobian is almost everywhere measurable** on `𝒲 × 𝔅`. -/
theorem aemeasurable_chartJacobian [Finite β] :
    AEMeasurable (fun p ↦ ENNReal.ofReal (chartJacobian hG e Ψ D p.1 p.2))
      (((Measure.pi fun _ ↦ haar G).prod (volume : Measure (σ → LieSpace hG))).restrict
        (𝒲 ×ˢ 𝔅)) := by
  refine ENNReal.measurable_ofReal.comp_aemeasurable (AEMeasurable.div ?_ ?_)
  · exact (Finset.measurable_prod _ fun s _ ↦ (measurable_haarDensity hG).comp
      ((measurable_pi_apply s).comp measurable_snd)).aemeasurable
  · refine aemeasurable_restrict_of_measurable_subtype
      (hΨ.measurableSet_base.prod hΨ.measurableSet_fiber) ?_
    have hc : Continuous fun p : ↥(𝒲 ×ˢ 𝔅) ↦
        (⟨uncurry Ψ p, mem_image_of_mem _ p.2⟩ : ↥(uncurry Ψ '' 𝒲 ×ˢ 𝔅)) :=
      (continuousOn_iff_continuous_domRestrict.1 hΨ.continuousOn).subtype_mk _
    exact hΨ.measurable_abs_det.comp hc.measurable

/-- **The Haar measure in adapted coordinates** (Core, the proof of
`thm:fluctuation-coordinates`(iii)): the image under `Ψ` of `𝒥(W, B) dB dW` on `𝒲 × 𝔅` is the
product of the Haar measures restricted to the image of `Ψ`. -/
theorem map_withDensity_chartJacobian :
    ((((Measure.pi fun _ ↦ haar G).prod volume).restrict (𝒲 ×ˢ 𝔅)).withDensity
        fun p ↦ ENNReal.ofReal (chartJacobian hG e Ψ D p.1 p.2)).map (uncurry Ψ) =
      (Measure.pi fun _ ↦ haar G).restrict (uncurry Ψ '' 𝒲 ×ˢ 𝔅) := by
  have h𝒲𝔅 := hΨ.measurableSet_base.prod hΨ.measurableSet_fiber
  set μ := ((Measure.pi fun _ ↦ haar G).prod (volume : Measure (σ → LieSpace hG))).restrict
    (𝒲 ×ˢ 𝔅) with hμ
  have hΨm : AEMeasurable (uncurry Ψ) μ := hΨ.continuousOn.aemeasurable h𝒲𝔅
  ext s hs
  have hsI := hs.inter hΨ.measurableSet_image
  have ht := hΨm.nullMeasurableSet_preimage hs
  rw [Measure.map_apply_of_aemeasurable (hΨm.mono_ac (withDensity_absolutelyContinuous _ _)) hs,
    withDensity_apply', ← lintegral_indicator₀ ht, Measure.restrict_apply hs,
    ← lintegral_indicator_one hsI,
    hΨ.lintegral_eq (H := (s ∩ _).indicator 1) (measurable_one.indicator hsI)
      fun V hV ↦ Set.indicator_of_notMem (fun h : V ∈ s ∩ _ ↦ hV h.2) _, hμ,
    ← Measure.prod_restrict,
    lintegral_prod _ (by
      rw [Measure.prod_restrict]; exact hΨ.aemeasurable_chartJacobian.indicator₀ ht)]
  refine setLIntegral_congr_fun hΨ.measurableSet_base fun W hW ↦
    setLIntegral_congr_fun hΨ.measurableSet_fiber fun B hB ↦ ?_
  by_cases hWB : Ψ W B ∈ s
  · rw [Set.indicator_of_mem (show (W, B) ∈ uncurry Ψ ⁻¹' s from hWB),
      Set.indicator_of_mem (show Ψ W B ∈ s ∩ uncurry Ψ '' 𝒲 ×ˢ 𝔅 from
        ⟨hWB, mem_image_of_mem (uncurry Ψ) (mk_mem_prod hW hB)⟩), Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem (show (W, B) ∉ uncurry Ψ ⁻¹' s from hWB),
      Set.indicator_of_notMem (fun h : Ψ W B ∈ s ∩ _ ↦ hWB h.1), zero_mul]

/-- **The adapted chart is a change of variables** (Core, the proof of
`thm:fluctuation-coordinates`(iii)): `Ψ` carries `𝒥(W, B) dB dW` on `𝒲 × 𝔅` to the product of the
Haar measures restricted to the image of `Ψ` (`map_withDensity_chartJacobian`). -/
theorem isChangeOfVariables :
    Measure.IsChangeOfVariables (uncurry Ψ)
      (((Measure.pi fun _ ↦ haar G).prod volume).restrict (𝒲 ×ˢ 𝔅))
      (fun p ↦ ENNReal.ofReal (chartJacobian hG e Ψ D p.1 p.2))
      ((Measure.pi fun _ ↦ haar G).restrict (uncurry Ψ '' 𝒲 ×ˢ 𝔅)) :=
  ⟨(hΨ.continuousOn.aemeasurable (hΨ.measurableSet_base.prod hΨ.measurableSet_fiber)).mono_ac
    (withDensity_absolutelyContinuous _ _), hΨ.map_withDensity_chartJacobian⟩

section Bochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability in adapted coordinates** (Core, the proof of
`thm:fluctuation-coordinates`(iii)): a function `g` of the gauge fields on `β`, with values in a
real normed space, is integrable on the image of `Ψ` if and only if
`(W, B) ↦ 𝒥(W, B) g(Ψ(W, B))` is integrable on `𝒲 × 𝔅`. -/
theorem integrableOn_image_iff_integrableOn_chartJacobian_smul (g : (β → G.carrier) → E) :
    IntegrableOn g (uncurry Ψ '' 𝒲 ×ˢ 𝔅) (Measure.pi fun _ ↦ haar G) ↔
      IntegrableOn (fun p ↦ chartJacobian hG e Ψ D p.1 p.2 • g (Ψ p.1 p.2)) (𝒲 ×ˢ 𝔅)
        ((Measure.pi fun _ ↦ haar G).prod volume) :=
  have h𝒲𝔅 := hΨ.measurableSet_base.prod hΨ.measurableSet_fiber
  integrableOn_image_iff_integrableOn_smul_of_map_withDensity h𝒲𝔅
    (hΨ.continuousOn.measurableEmbedding h𝒲𝔅 hΨ.injOn) hΨ.aemeasurable_chartJacobian
    (fun _ _ ↦ chartJacobian_nonneg hG e Ψ D _ _) hΨ.map_withDensity_chartJacobian g

/-- **The Haar measure in adapted coordinates, for vector-valued functions** (Core, the proof of
`thm:fluctuation-coordinates`(iii)): for every function `g` of the gauge fields on `β` with values
in a real normed space, the integral of `g` over the image of `Ψ` is the integral of
`𝒥(W, B) g(Ψ(W, B))` over `𝒲 × 𝔅`.  No integrability is assumed, and no `CompleteSpace`, as in
Mathlib; for a space which is not complete both sides are `0`. -/
theorem integral_image_eq_integral_chartJacobian_smul (g : (β → G.carrier) → E) :
    ∫ V in uncurry Ψ '' 𝒲 ×ˢ 𝔅, g V ∂(Measure.pi fun _ ↦ haar G) =
      ∫ p in 𝒲 ×ˢ 𝔅, chartJacobian hG e Ψ D p.1 p.2 • g (Ψ p.1 p.2)
        ∂((Measure.pi fun _ ↦ haar G).prod volume) :=
  have h𝒲𝔅 := hΨ.measurableSet_base.prod hΨ.measurableSet_fiber
  integral_image_eq_integral_smul_of_map_withDensity h𝒲𝔅
    (hΨ.continuousOn.measurableEmbedding h𝒲𝔅 hΨ.injOn) hΨ.aemeasurable_chartJacobian
    (fun _ _ ↦ chartJacobian_nonneg hG e Ψ D _ _) hΨ.map_withDensity_chartJacobian g

/-- **The Haar measure in adapted coordinates, as an iterated integral** (Core, the proof of
`thm:fluctuation-coordinates`(iii)): for a function `g` of the gauge fields on `β` with values in a
real normed space, integrable on the image of `Ψ`,

`∫_{Ψ(𝒲 × 𝔅)} g dV = ∫_𝒲 ∫_𝔅 𝒥(W, B) g(Ψ(W, B)) dB dW`.

It is the form of `lintegral_eq` for the Bochner integral. -/
theorem integral_image_eq_integral_integral_chartJacobian_smul {g : (β → G.carrier) → E}
    (hg : IntegrableOn g (uncurry Ψ '' 𝒲 ×ˢ 𝔅) (Measure.pi fun _ ↦ haar G)) :
    ∫ V in uncurry Ψ '' 𝒲 ×ˢ 𝔅, g V ∂(Measure.pi fun _ ↦ haar G) =
      ∫ W in 𝒲, ∫ B in 𝔅, chartJacobian hG e Ψ D W B • g (Ψ W B)
        ∂volume ∂(Measure.pi fun _ ↦ haar G) := by
  rw [hΨ.integral_image_eq_integral_chartJacobian_smul]
  exact setIntegral_prod _ ((hΨ.integrableOn_image_iff_integrableOn_chartJacobian_smul g).1 hg)

/-- **The change of variables to adapted coordinates** (Core, `thm:fluctuation-coordinates`(iii),
`eq:fluctuation-jacobian`, for any map `M`), for vector-valued functions: for a bounded Borel
function `f` of the gauge fields on `κ` and an integrable function `F` of the gauge fields on `β`,
with values in a real normed space, which vanishes off the image of `Ψ`,

`∫ f(M(V)) F(V) dV = ∫_𝒲 f(W) ∫_𝔅 𝒥(W, B) F(Ψ(W, B)) dB dW`.

The Core takes `F` real, bounded and Borel; such a function is integrable, the Haar measure being
finite (`Integrable.of_bound`), and this case is `integral_eq`.  No `CompleteSpace` is assumed, as
in Mathlib; for a space which is not complete both sides are `0`.

The Jacobian `𝒥 = chartJacobian hG e Ψ D` is `∏ haarDensity(B(s)) / |det ∂_κ M|` in the
exponential charts centred at `Ψ(W, B)` and at `M(Ψ(W, B))`; it is neither the formula
`eq:jacobian` nor `eq:central-change` of the Core, and on the lattice its equality with
`fluctJacobian` (`eq:jacobian`) is `chartJacobian_eq_fluctJacobian`. -/
theorem integral_smul_eq {f : (κ → G.carrier) → ℝ} (hf : Measurable f)
    (hfb : ∃ C, ∀ W, |f W| ≤ C) {F : (β → G.carrier) → E}
    (hF : Integrable F (Measure.pi fun _ ↦ haar G))
    (hF0 : ∀ V, V ∉ uncurry Ψ '' 𝒲 ×ˢ 𝔅 → F V = 0) :
    ∫ V, f (M V) • F V ∂(Measure.pi fun _ ↦ haar G) =
      ∫ W in 𝒲, f W • ∫ B in 𝔅, chartJacobian hG e Ψ D W B • F (Ψ W B)
        ∂volume ∂(Measure.pi fun _ ↦ haar G) := by
  -- `M` is continuous on the image of `Ψ`, so that `V ↦ f(M(V)) F(V)` is integrable there
  have hM : ContinuousOn M (uncurry Ψ '' 𝒲 ×ˢ 𝔅) := by
    rintro _ ⟨⟨W, B⟩, ⟨hW, hB⟩, rfl⟩
    exact (hΨ.continuousAt W hW B hB).continuousWithinAt
  obtain ⟨C, hC⟩ := hfb
  have hint : IntegrableOn (fun V ↦ f (M V) • F V) (uncurry Ψ '' 𝒲 ×ˢ 𝔅)
      (Measure.pi fun _ ↦ haar G) :=
    hF.integrableOn.bdd_smul C
      (hf.comp_aemeasurable (hM.aemeasurable hΨ.measurableSet_image)).aestronglyMeasurable
      (.of_forall fun V ↦ hC (M V))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun V hV ↦ by rw [hF0 V hV, smul_zero],
    hΨ.integral_image_eq_integral_integral_chartJacobian_smul hint]
  refine setIntegral_congr_fun hΨ.measurableSet_base fun W hW ↦ ?_
  rw [← integral_smul]
  refine setIntegral_congr_fun hΨ.measurableSet_fiber fun B hB ↦ ?_
  rw [hΨ.apply_chart_eq W hW B hB, smul_comm]

end Bochner

/-- **The change of variables to adapted coordinates** (Core, `thm:fluctuation-coordinates`(iii),
`eq:fluctuation-jacobian`, for any map `M`), for real functions: for a bounded Borel function `f` of
the gauge fields on `κ` and a bounded Borel function `F` of the gauge fields on `β` which vanishes
off the image of `Ψ`,

`∫ f(M(V)) F(V) dV = ∫_𝒲 f(W) ∫_𝔅 F(Ψ(W, B)) 𝒥(W, B) dB dW`.

It is `integral_smul_eq` for `ℝ`-valued functions. -/
theorem integral_eq {f : (κ → G.carrier) → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ W, |f W| ≤ C)
    {F : (β → G.carrier) → ℝ} (hF : Measurable F) (hFb : ∃ C, ∀ V, |F V| ≤ C)
    (hF0 : ∀ V, V ∉ uncurry Ψ '' 𝒲 ×ˢ 𝔅 → F V = 0) :
    ∫ V, f (M V) * F V ∂(Measure.pi fun _ ↦ haar G) =
      ∫ W in 𝒲, f W * ∫ B in 𝔅, F (Ψ W B) * chartJacobian hG e Ψ D W B
        ∂volume ∂(Measure.pi fun _ ↦ haar G) := by
  obtain ⟨C, hC⟩ := hFb
  simpa only [smul_eq_mul, mul_comm (chartJacobian hG e Ψ D _ _)] using
    hΨ.integral_smul_eq hf hfb (.of_bound hF.aestronglyMeasurable C (.of_forall hC)) hF0

end IsAdaptedChart

end AdaptedChart

end WilsonLoop

end CoreLean
