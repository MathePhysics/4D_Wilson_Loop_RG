module

public import Mathlib.MeasureTheory.Integral.Prod
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.FiberChart
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Group.Prod
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Integrals over the fibres of a linear surjection: `∫ δ(Tx − y) f(x) dx`

Let `T : E →ₗ[ℝ] F` be a surjective linear map of finite-dimensional real vector spaces with
additive Haar measures `μ` on `E` and `ν` on `F`.  The *fibre measure* on `T⁻¹(y) = x₀ + ker T` is
the multiple of the translated Haar measure of `ker T` for which `μ` disintegrates along `T` as
`μ = ∫ (fibre measure at y) dν(y)`:
`∫_F ∫ f d(fibre measure at y) dν(y) = ∫_E f dμ` (`LinearMap.lintegral_lintegral_fiberMeasure`,
`LinearMap.integral_fiberIntegral`).  The *fibre integral*

`∫ δ(Tx − y) f(x) dx`

is the integral of `f` against it.  Both are computed in any *chart adapted to `T`*: a continuous
additive isomorphism `Φ : E' × F ≃ₜ+ E` with `T (Φ (x', y)) = y`, `E'` any second-countable
locally compact group with a Haar measure `μ'`.  Then (`LinearMap.fiberMeasure_eq`,
`LinearMap.fiberIntegral_eq`)

`∫ δ(Tx − y) f(x) dx = c(Φ) ∫_{E'} f(Φ(x', y)) dμ'(x')`,

`c(Φ)` the Haar scalar factor of `Φ` relative to `μ' × ν` and `μ`
(`ContinuousAddEquiv.addHaarScalarFactor`).  With `Φ(x', y) = C x' + h y`, `T C = 0`, `T h = id`,
this is the change of variables `x = C x' + h y` of the proof of [WL] `lem:zero-coupling-family`
(`LinearMap.fiberIntegral_eq_of_coprod`).

## Main definitions

* `LinearMap.fiberMeasure T y μ ν`: the fibre measure on `T⁻¹(y)`, the image of a Haar measure of
  `ker T` under `z ↦ z + s y` (for a right inverse `s` of `T`), scaled by the Haar scalar factor of
  the chart `(z, y) ↦ z + s y`; `0` when `T` is not surjective.
* `LinearMap.fiberIntegral T f y μ ν`: the fibre integral `∫ δ(Tx − y) f(x) dx`, the integral of
  `f` against `T.fiberMeasure y μ ν`.  The measures default to `volume`.

## Main statements

* `LinearMap.fiberMeasure_eq`, `LinearMap.fiberIntegral_eq`: **the fibre measure and the fibre
  integral in any chart adapted to `T`**; in particular they depend neither on the right inverse
  nor on the Haar measure of `ker T` chosen in the definition.
* `LinearMap.fiberIntegral_eq_of_coprod`: the same for the chart `x = C x' + h y`.
* `LinearMap.fiberIntegral_eq_of_triangular`: the same for a map `T` which is block triangular in
  a measure-preserving splitting `x ↦ (x', y')`, `T x = A x' + D y'`, `D` an isomorphism:
  the factor is `c(D)⁻¹` (`ContinuousLinearEquiv.addHaarScalarFactor_skewProd`).
* `LinearMap.lintegral_lintegral_fiberMeasure`, `LinearMap.integral_fiberIntegral`,
  `LinearMap.integrable_fiberIntegral`: **the disintegration** of `μ` along `T`, which fixes the
  normalisation.
* `LinearMap.ae_fiberMeasure`: the fibre measure lives on `T⁻¹(y)`; hence
  `LinearMap.fiberIntegral_congr`.
* `LinearMap.fiberMeasure_comp_equiv`, `LinearMap.fiberIntegral_comp_equiv`: the fibre measures
  are carried, and the fibre integral is invariant, under measure-preserving linear isomorphisms
  of `E` and `F` which intertwine the maps.
* Linearity, monotonicity and positivity: `LinearMap.fiberIntegral_add`,
  `LinearMap.fiberIntegral_smul`, `LinearMap.fiberIntegral_neg`, `LinearMap.fiberIntegral_mono`,
  `LinearMap.fiberIntegral_nonneg`.

## Implementation notes

* The definition is relative to the Haar measures `μ`, `ν` and to nothing else: no inner product
  is used.  For inner product spaces with their volumes, the factor is `det(T T^*)^{-1/2}`
  (`LinearMap.fiberIntegral_eq_inv_sqrt_det_smul_integral`).
* **Junk value.**  For `T` not surjective the fibre measure, hence the fibre integral, is `0`
  (`LinearMap.fiberMeasure_of_not_surjective`); a fibre integral of a function that is not
  integrable on the fibre is `0` (Bochner integral).

A Mathlib candidate, near `Mathlib/MeasureTheory/Measure/Haar/Disintegration.lean`, whose
`LinearMap.exists_map_addHaar_eq_smul_addHaar` is the statement that the image of `μ` under `T`
is a multiple of `ν`.

## References

* [WL] `eq:gaussian-normalisation`, `lem:zero-coupling-family` (proof).
-/

open MeasureTheory Measure Function
open scoped ENNReal NNReal

noncomputable section

namespace LinearMap

variable {E F E' V G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [FiniteDimensional ℝ F]
  [AddCommGroup E'] [TopologicalSpace E'] [IsTopologicalAddGroup E'] [MeasurableSpace E']
  [BorelSpace E'] [LocallyCompactSpace E'] [SecondCountableTopology E']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### Charts adapted to `T` -/

section Chart

variable {T : E →ₗ[ℝ] F}

/-- The chart of a right inverse as a continuous additive isomorphism. -/
abbrev chart (s : F →ₗ[ℝ] E) (hs : T ∘ₗ s = id) : (ker T × F) ≃ₜ+ E :=
  (T.fiberChart s hs).toContinuousLinearEquiv.toContinuousAddEquiv

/-- The kernel part `x' ↦ Φ (x', 0)` of a chart `Φ` adapted to `T`, as an isomorphism onto
`ker T`. -/
def chartKer (Φ : (E' × F) ≃ₜ+ E) (hΦ : ∀ p, T (Φ p) = p.2) : E' ≃ₜ+ ker T where
  toFun x := ⟨Φ (x, 0), hΦ (x, 0)⟩
  invFun z := (Φ.symm z).1
  left_inv x := by simp
  right_inv z := Subtype.ext <| by
    have h2 : (Φ.symm z).2 = 0 := by simpa [mem_ker.1 z.2] using (hΦ (Φ.symm z)).symm
    change Φ ((Φ.symm z).1, 0) = z
    rw [← h2, Prod.mk.eta, Φ.apply_symm_apply]
  map_add' x x' := Subtype.ext <| by
    change Φ (x + x', 0) = Φ (x, 0) + Φ (x', 0)
    rw [← map_add, Prod.mk_add_mk, add_zero]
  continuous_toFun := ((map_continuous Φ).comp (.prodMk_left 0)).subtype_mk _
  continuous_invFun := continuous_fst.comp ((map_continuous Φ.symm).comp continuous_subtype_val)

/-- The shear `(z, y) ↦ (z + D y, y)` of `ker T × F`, for `D` additive and continuous. -/
def shear (D : F →+ ker T) (hD : Continuous D) : (ker T × F) ≃ₜ+ (ker T × F) where
  toFun p := (p.1 + D p.2, p.2)
  invFun p := (p.1 - D p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
    abel
  continuous_toFun := (continuous_fst.add (hD.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub (hD.comp continuous_snd)).prodMk continuous_snd

variable (μ : Measure E) (ν : Measure F) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]

/-- The measure `μ'` pushed to the fibre `T⁻¹(y)` by a chart adapted to `T`, scaled by the Haar
scalar factor of the chart. -/
abbrev chartMeasure (μ' : Measure E') [μ'.IsAddHaarMeasure] (Φ : (E' × F) ≃ₜ+ E)
    (y : F) : Measure E :=
  Φ.addHaarScalarFactor (μ'.prod ν) μ • μ'.map fun x ↦ Φ (x, y)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsTopologicalAddGroup E'] [LocallyCompactSpace E']
  [SecondCountableTopology E'] in
private theorem measurableEmbedding_chart (Φ : (E' × F) ≃ₜ+ E) (y : F) :
    MeasurableEmbedding fun x ↦ Φ (x, y) :=
  Φ.toHomeomorph.toMeasurableEquiv.measurableEmbedding.comp (measurableEmbedding_prod_mk_right y)

/-- **Comparison of a chart adapted to `T` with the chart of a right inverse.** -/
private theorem chartMeasure_eq (s : F →ₗ[ℝ] E) (hs : T ∘ₗ s = id) (μK : Measure (ker T))
    [μK.IsAddHaarMeasure] (μ' : Measure E') [μ'.IsAddHaarMeasure] (Φ : (E' × F) ≃ₜ+ E)
    (hΦ : ∀ p, T (Φ p) = p.2) (y : F) :
    chartMeasure μ ν μ' Φ y = chartMeasure μ ν μK (chart s hs) y := by
  have hsy : ∀ y, T (s y) = y := fun y ↦ congr($hs y)
  set C := chartKer Φ hΦ
  -- the translation `D y = Φ (0, y) - s y` along `ker T`
  let D : F →+ ker T :=
    { toFun y := ⟨Φ (0, y) - s y, mem_ker.2 (by simp [hΦ, hsy])⟩
      map_zero' := Subtype.ext (by simp)
      map_add' y y' := Subtype.ext <| by
        change Φ (0, y + y') - s (y + y') = Φ (0, y) - s y + (Φ (0, y') - s y')
        rw [show ((0 : E'), y + y') = (0, y) + (0, y') by simp, map_add, map_add]
        abel }
  have hD : Continuous D := Continuous.subtype_mk
    (((map_continuous Φ).comp (.prodMk_right 0)).sub s.continuous_of_finiteDimensional) _
  have hΦC : ∀ x y, Φ (x, y) = chart s hs (C x + D y, y) := fun x y ↦ by
    change Φ (x, y) = Φ (x, 0) + (Φ (0, y) - s y) + s y
    rw [add_assoc, sub_add_cancel, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hdecomp : Φ = ((ContinuousAddEquiv.prodCongr C (ContinuousAddEquiv.refl F)).trans
      (shear D hD)).trans (chart s hs) := by
    ext ⟨x, y⟩
    exact hΦC x y
  have hshear : (shear D hD).addHaarScalarFactor (μK.prod ν) (μK.prod ν) = 1 :=
    MeasurePreserving.addHaarScalarFactor_eq_one
      (measurePreserving_add_comp_snd_prod μK ν hD.measurable)
  have hc : Φ.addHaarScalarFactor (μ'.prod ν) μ =
      C.addHaarScalarFactor μ' μK * (chart s hs).addHaarScalarFactor (μK.prod ν) μ := by
    conv_lhs => rw [hdecomp]
    rw [ContinuousAddEquiv.addHaarScalarFactor_trans (μK.prod ν),
      ContinuousAddEquiv.addHaarScalarFactor_trans (μK.prod ν),
      ContinuousAddEquiv.addHaarScalarFactor_prodCongr, ContinuousAddEquiv.addHaarScalarFactor_refl,
      hshear, mul_one, mul_one]
  have hmap : (μ'.map fun x ↦ Φ (x, y)) =
      (C.addHaarScalarFactor μ' μK)⁻¹ • μK.map fun z ↦ chart s hs (z, y) := by
    have hcomp : (fun x ↦ Φ (x, y)) = (fun z ↦ chart s hs (z, y)) ∘ (· + D y) ∘ C :=
      funext fun x ↦ hΦC x y
    rw [hcomp, ← Measure.map_map (measurableEmbedding_chart _ y).measurable
        ((measurable_add_const _).comp (map_continuous C).measurable),
      ← Measure.map_map (measurable_add_const _) (map_continuous C).measurable,
      C.map_eq_inv_addHaarScalarFactor_smul μ' μK,
      Measure.map_smul _ (measurable_add_const _).aemeasurable, map_add_right_eq_self,
      Measure.map_smul _ (measurableEmbedding_chart _ y).measurable.aemeasurable]
  rw [chartMeasure, chartMeasure, hmap, smul_smul, hc, mul_right_comm,
    mul_inv_cancel₀ (C.addHaarScalarFactor_ne_zero μ' μK), one_mul]

end Chart

/-! ### The fibre measure and the fibre integral -/

variable {T : E →ₗ[ℝ] F} (μ : Measure E) (ν : Measure F) [μ.IsAddHaarMeasure]
  [ν.IsAddHaarMeasure]

variable (T) in
open Classical in
/-- **The fibre measure** on `T⁻¹(y)`, relative to Haar measures `μ` on `E` and `ν` on `F`: the
image of a Haar measure `dz` of `ker T` under `z ↦ z + s y`, for a right inverse `s` of `T`,
scaled by the Haar scalar factor of the chart `(z, y) ↦ z + s y` relative to `dz × ν` and `μ`.  It
does not depend on these choices and can be computed in any chart adapted to `T`
(`LinearMap.fiberMeasure_eq`).  It is normalised by the disintegration
`∫_F ∫ f d(T.fiberMeasure y μ ν) dν(y) = ∫_E f dμ`
(`LinearMap.lintegral_lintegral_fiberMeasure`).  It is `0` when `T` is not surjective.  The
measures default to `volume`. -/
def fiberMeasure (y : F) (μ : Measure E := by volume_tac) (ν : Measure F := by volume_tac)
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] : Measure E :=
  if h : ∃ s : F →ₗ[ℝ] E, T ∘ₗ s = id then
    chartMeasure μ ν (addHaar : Measure (ker T)) (chart h.choose h.choose_spec) y
  else 0

variable (T) in
/-- **The fibre integral** `∫ δ(Tx − y) f(x) dx` of `f` over `T⁻¹(y)`, relative to Haar measures
`μ` on `E` and `ν` on `F`: the integral of `f` against the fibre measure `T.fiberMeasure y μ ν`.
In a chart `Φ : E' × F ≃ₜ+ E` adapted to `T` it is `c(Φ) ∫_{E'} f(Φ(x', y)) dμ'(x')`
(`LinearMap.fiberIntegral_eq`); this is the change of variables of [WL]
`lem:zero-coupling-family`.  Its normalisation is that of the disintegration
`∫_F (∫ δ(Tx − y) f(x) dx) dν(y) = ∫_E f dμ` (`LinearMap.integral_fiberIntegral`).  It is `0`
when `T` is not surjective, and when `f` is not integrable on the fibre.  The measures default
to `volume`. -/
def fiberIntegral (f : E → G) (y : F) (μ : Measure E := by volume_tac)
    (ν : Measure F := by volume_tac) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] : G :=
  ∫ x, f x ∂T.fiberMeasure y μ ν

/-- The fibre integral is the integral against the fibre measure. -/
theorem fiberIntegral_def (f : E → G) (y : F) :
    T.fiberIntegral f y μ ν = ∫ x, f x ∂T.fiberMeasure y μ ν :=
  rfl

/-- The junk value: for `T` not surjective the fibre measure vanishes. -/
theorem fiberMeasure_of_not_surjective (hT : ¬Surjective T) (y : F) :
    T.fiberMeasure y μ ν = 0 := by
  classical
  exact dite_eq_right (exists_rightInverse_iff_surjective.not.2 hT)

/-- The junk value: for `T` not surjective the fibre integral vanishes. -/
theorem fiberIntegral_of_not_surjective (hT : ¬Surjective T) (f : E → G) (y : F) :
    T.fiberIntegral f y μ ν = 0 := by
  rw [fiberIntegral_def, fiberMeasure_of_not_surjective μ ν hT, integral_zero_measure]

/-- **The fibre measure in a chart adapted to `T`**: for a continuous additive isomorphism
`Φ : E' × F ≃ₜ+ E` with `T (Φ (x', y)) = y` and a Haar measure `μ'` on `E'`, the fibre measure on
`T⁻¹(y)` is the image of `μ'` under `x' ↦ Φ (x', y)`, scaled by the Haar scalar factor `c(Φ)` of
`Φ` relative to `μ' × ν` and `μ`.  The factor of the inverse chart `x ↦ (x', T x)` is `c(Φ)⁻¹`
(`ContinuousAddEquiv.addHaarScalarFactor_symm`). -/
theorem fiberMeasure_eq (μ' : Measure E') [μ'.IsAddHaarMeasure] (Φ : (E' × F) ≃ₜ+ E)
    (hΦ : ∀ p, T (Φ p) = p.2) (y : F) :
    T.fiberMeasure y μ ν = Φ.addHaarScalarFactor (μ'.prod ν) μ • μ'.map fun x ↦ Φ (x, y) := by
  have h : ∃ s : F →ₗ[ℝ] E, T ∘ₗ s = id :=
    exists_rightInverse_iff_surjective.2 fun y ↦ ⟨Φ (0, y), hΦ (0, y)⟩
  rw [fiberMeasure, dite_eq_left h]
  exact (chartMeasure_eq μ ν _ _ _ μ' Φ hΦ y).symm

/-- The fibre measure in the chart `(z, y) ↦ z + s y` of a right inverse `s`, with any Haar
measure `μK` on `ker T`. -/
theorem fiberMeasure_eq_fiberChart (s : F →ₗ[ℝ] E) (hs : T ∘ₗ s = id) (μK : Measure (ker T))
    [μK.IsAddHaarMeasure] (y : F) :
    T.fiberMeasure y μ ν =
      ((T.fiberChart s hs).toContinuousLinearEquiv.toContinuousAddEquiv.addHaarScalarFactor
        (μK.prod ν) μ) • μK.map fun z : ker T ↦ (z : E) + s y :=
  fiberMeasure_eq μ ν μK _ (T.apply_fiberChart s hs) y

/-- **The fibre integral in a chart adapted to `T`** (the change of variables of [WL]
`lem:zero-coupling-family`): for a continuous additive isomorphism `Φ : E' × F ≃ₜ+ E` with
`T (Φ (x', y)) = y` and a Haar measure `μ'` on `E'`,
`∫ δ(Tx − y) f(x) dx = c(Φ) ∫_{E'} f(Φ(x', y)) dμ'(x')`, `c(Φ)` the Haar scalar factor of `Φ`
relative to `μ' × ν` and `μ`. -/
theorem fiberIntegral_eq (μ' : Measure E') [μ'.IsAddHaarMeasure] (Φ : (E' × F) ≃ₜ+ E)
    (hΦ : ∀ p, T (Φ p) = p.2) (f : E → G) (y : F) :
    T.fiberIntegral f y μ ν =
      (Φ.addHaarScalarFactor (μ'.prod ν) μ : ℝ) • ∫ x, f (Φ (x, y)) ∂μ' := by
  rw [fiberIntegral_def, fiberMeasure_eq μ ν μ' Φ hΦ, integral_smul_nnreal_measure,
    (measurableEmbedding_chart Φ y).integral_map, NNReal.smul_def]

/-- **The fibre integral in the chart `x = C x' + h y`** ([WL] `lem:zero-coupling-family`, proof):
if `T C = 0`, `T h = id` and `(x', y) ↦ C x' + h y` is bijective, then
`∫ δ(Tx − y) f(x) dx = c ∫_V f(C x' + h y) dμ'(x')`, `c` the Haar scalar factor of that map. -/
theorem fiberIntegral_eq_of_coprod (μ' : Measure V) [μ'.IsAddHaarMeasure] {C : V →ₗ[ℝ] E}
    {h : F →ₗ[ℝ] E} (hC : T ∘ₗ C = 0) (hh : T ∘ₗ h = id) (hbij : Bijective (C.coprod h))
    (f : E → G) (y : F) :
    T.fiberIntegral f y μ ν =
      ((LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv.toContinuousAddEquiv
        |>.addHaarScalarFactor (μ'.prod ν) μ : ℝ) • ∫ x, f (C x + h y) ∂μ' :=
  fiberIntegral_eq μ ν μ' _ (fun p ↦ by simpa using congr($hC p.1 + $hh p.2)) f y

/-- **The fibre integral of a block-triangular map** ([WL] `lem:zero-coupling-family`, proof): if
a measure-preserving linear isomorphism `ι : E ≃ V × W` splits `T` as `T x = A x' + D y'`,
`(x', y') = ι x`, with `D : W ≃ F`, then

`∫ δ(Tx − y) f(x) dx = c(D)⁻¹ ∫_V f(ι⁻¹(x', D⁻¹(y − A x'))) dμ'(x')`,

`c(D)` the Haar scalar factor of `D` relative to `ρ` and `ν` (`|det D|` when `W = F` with the same
measure, `ContinuousLinearEquiv.coe_addHaarScalarFactor_self_eq_abs_det`): the chart
`x ↦ (x', T x)` is block triangular with the diagonal blocks `1` and `D`
(`ContinuousLinearEquiv.addHaarScalarFactor_skewProd`). -/
theorem fiberIntegral_eq_of_triangular {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] (μ' : Measure V) (ρ : Measure W)
    [μ'.IsAddHaarMeasure] [ρ.IsAddHaarMeasure] (ι : E ≃L[ℝ] V × W)
    (hι : MeasurePreserving ι μ (μ'.prod ρ)) (D : W ≃L[ℝ] F) (A : V →L[ℝ] F)
    (hT : ∀ x, T x = A (ι x).1 + D (ι x).2) (f : E → G) (y : F) :
    T.fiberIntegral f y μ ν =
      (D.toContinuousAddEquiv.addHaarScalarFactor ρ ν : ℝ)⁻¹ •
        ∫ x', f (ι.symm (x', D.symm (y - A x'))) ∂μ' := by
  set Ψ := ι.trans ((ContinuousLinearEquiv.refl ℝ V).skewProd D A)
  have hΦ : ∀ p, T (Ψ.toContinuousAddEquiv.symm p) = p.2 := fun p ↦ by
    have h := congrArg Prod.snd (Ψ.apply_symm_apply p)
    rw [hT, add_comm]
    exact h
  rw [fiberIntegral_eq μ ν μ' _ hΦ, ContinuousAddEquiv.addHaarScalarFactor_symm,
    show Ψ.toContinuousAddEquiv = ι.toContinuousAddEquiv.trans
      ((ContinuousLinearEquiv.refl ℝ V).skewProd D A).toContinuousAddEquiv from rfl,
    ContinuousAddEquiv.addHaarScalarFactor_trans (μ'.prod ρ) (μ'.prod ν),
    hι.addHaarScalarFactor_eq_one, one_mul, ContinuousLinearEquiv.addHaarScalarFactor_skewProd,
    (MeasurePreserving.id μ').addHaarScalarFactor_eq_one, one_mul, NNReal.coe_inv]
  rfl

/-- The fibre integral in the chart `(z, y) ↦ z + s y` of a right inverse `s`, with any Haar
measure `μK` on `ker T`. -/
theorem fiberIntegral_eq_fiberChart (s : F →ₗ[ℝ] E) (hs : T ∘ₗ s = id) (μK : Measure (ker T))
    [μK.IsAddHaarMeasure] (f : E → G) (y : F) :
    T.fiberIntegral f y μ ν =
      ((T.fiberChart s hs).toContinuousLinearEquiv.toContinuousAddEquiv.addHaarScalarFactor
        (μK.prod ν) μ : ℝ) • ∫ z, f (z + s y) ∂μK :=
  fiberIntegral_eq μ ν μK _ (T.apply_fiberChart s hs) f y

/-! ### The fibre measure lives on the fibre -/

/-- **The fibre measure lives on the fibre**: `T x = y` for almost every `x`. -/
theorem ae_fiberMeasure (y : F) : ∀ᵐ x ∂T.fiberMeasure y μ ν, T x = y := by
  by_cases hT : Surjective T
  · obtain ⟨s, hs⟩ := exists_rightInverse_iff_surjective.2 hT
    rw [fiberMeasure_eq μ ν addHaar (chart s hs) (T.apply_fiberChart s hs)]
    exact ae_smul_measure (((measurableEmbedding_chart _ y).ae_map_iff).2
      (Filter.Eventually.of_forall fun z ↦ T.apply_fiberChart s hs (z, y))) _
  · simp [fiberMeasure_of_not_surjective μ ν hT]

/-- The fibre integral depends only on the values of `f` on the fibre. -/
theorem fiberIntegral_congr {f g : E → G} {y : F} (h : ∀ x, T x = y → f x = g x) :
    T.fiberIntegral f y μ ν = T.fiberIntegral g y μ ν :=
  integral_congr_ae ((ae_fiberMeasure μ ν y).mono h)

/-! ### Linearity and positivity -/

/-- The fibre integral is additive on functions integrable on the fibre. -/
theorem fiberIntegral_add {f g : E → G} {y : F} (hf : Integrable f (T.fiberMeasure y μ ν))
    (hg : Integrable g (T.fiberMeasure y μ ν)) :
    T.fiberIntegral (f + g) y μ ν = T.fiberIntegral f y μ ν + T.fiberIntegral g y μ ν :=
  integral_add hf hg

/-- The fibre integral commutes with scalar multiplication. -/
theorem fiberIntegral_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 G]
    [SMulCommClass ℝ 𝕜 G] (c : 𝕜) (f : E → G) (y : F) :
    T.fiberIntegral (c • f) y μ ν = c • T.fiberIntegral f y μ ν :=
  integral_smul c f

/-- The fibre integral commutes with negation. -/
theorem fiberIntegral_neg (f : E → G) (y : F) :
    T.fiberIntegral (-f) y μ ν = -T.fiberIntegral f y μ ν :=
  integral_neg f

/-- The fibre integral is monotone on functions integrable on the fibre. -/
theorem fiberIntegral_mono {f g : E → ℝ} {y : F} (hf : Integrable f (T.fiberMeasure y μ ν))
    (hg : Integrable g (T.fiberMeasure y μ ν)) (h : f ≤ g) :
    T.fiberIntegral f y μ ν ≤ T.fiberIntegral g y μ ν :=
  integral_mono hf hg h

/-- The fibre integral of a nonnegative function is nonnegative. -/
theorem fiberIntegral_nonneg {f : E → ℝ} (hf : 0 ≤ f) (y : F) : 0 ≤ T.fiberIntegral f y μ ν :=
  integral_nonneg hf

/-! ### The disintegration of a Haar measure along `T` -/

/-- **The disintegration of `μ` along the fibres of `T`**, for measurable `f ≥ 0`:
`∫_F ∫ f d(T.fiberMeasure y μ ν) dν(y) = ∫_E f dμ`, for `T` surjective. -/
theorem lintegral_lintegral_fiberMeasure (hT : Surjective T) {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, ∫⁻ x, f x ∂T.fiberMeasure y μ ν ∂ν = ∫⁻ x, f x ∂μ := by
  obtain ⟨s, hs⟩ := exists_rightInverse_iff_surjective.2 hT
  set Φ := chart s hs
  simp_rw [fiberMeasure_eq μ ν (addHaar : Measure (ker T)) Φ (T.apply_fiberChart s hs),
    lintegral_smul_measure, (measurableEmbedding_chart Φ _).lintegral_map, ENNReal.smul_def,
    smul_eq_mul]
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    ← lintegral_prod_symm (fun p ↦ f (Φ p)) (hf.comp (map_continuous Φ).measurable).aemeasurable,
    ← lintegral_map hf (map_continuous Φ).measurable,
    Φ.map_eq_inv_addHaarScalarFactor_smul (addHaar.prod ν) μ,
    lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ← mul_assoc, ← ENNReal.coe_mul,
    mul_inv_cancel₀ (Φ.addHaarScalarFactor_ne_zero _ _), ENNReal.coe_one, one_mul]

/-- **The fibre integral of an integrable function is integrable.** -/
theorem integrable_fiberIntegral {f : E → G} (hf : Integrable f μ) :
    Integrable (T.fiberIntegral f · μ ν) ν := by
  by_cases hT : Surjective T
  · obtain ⟨s, hs⟩ := exists_rightInverse_iff_surjective.2 hT
    rw [show (T.fiberIntegral f · μ ν) = fun y ↦ _ from
      funext (fiberIntegral_eq_fiberChart μ ν s hs (addHaar : Measure (ker T)) f)]
    exact (((chart s hs).integrable_comp_iff (addHaar.prod ν) μ).2 hf).integral_prod_right.smul _
  · simp_rw [fiberIntegral_of_not_surjective μ ν hT]
    exact integrable_zero _ _ _

/-- **The disintegration of `μ` along the fibres of `T`**:
`∫_F (∫ δ(Tx − y) f(x) dx) dν(y) = ∫_E f dμ` for `T` surjective and `f` integrable.  This fixes
the normalisation of the fibre integral. -/
theorem integral_fiberIntegral (hT : Surjective T) {f : E → G} (hf : Integrable f μ) :
    ∫ y, T.fiberIntegral f y μ ν ∂ν = ∫ x, f x ∂μ := by
  obtain ⟨s, hs⟩ := exists_rightInverse_iff_surjective.2 hT
  set Φ := chart s hs
  have hE : ∫ x, f x ∂μ = (Φ.addHaarScalarFactor (addHaar.prod ν) μ : ℝ) •
      ∫ p, f (Φ p) ∂((addHaar : Measure (ker T)).prod ν) := by
    rw [Φ.integral_comp_eq_inv_addHaarScalarFactor_smul (addHaar.prod ν) μ, smul_inv_smul₀
      (NNReal.coe_ne_zero.2 (Φ.addHaarScalarFactor_ne_zero _ _))]
  rw [show (T.fiberIntegral f · μ ν) = fun y ↦ _ from
      funext (fiberIntegral_eq_fiberChart μ ν s hs (addHaar : Measure (ker T)) f),
    hE, integral_smul, integral_prod_symm _ ((Φ.integrable_comp_iff (addHaar.prod ν) μ).2 hf)]
  rfl

/-! ### Invariance under linear isomorphisms -/

section Equiv

variable {E₂ F₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  [FiniteDimensional ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [MeasurableSpace F₂] [BorelSpace F₂]
  [FiniteDimensional ℝ F₂]
  {T₂ : E₂ →ₗ[ℝ] F₂} (μ₂ : Measure E₂) (ν₂ : Measure F₂) [μ₂.IsAddHaarMeasure]
  [ν₂.IsAddHaarMeasure]

/-- **The fibre measure is carried by measure-preserving isomorphisms which intertwine the maps**:
if `e : E ≃ E₂` and `f : F ≃ F₂` are linear, preserve the Haar measures, and `T₂ ∘ e = f ∘ T`,
then the fibre measure of `T₂` over `f y` is the image under `e` of the fibre measure of `T` over
`y`.  In a chart `Φ` adapted to `T`, the chart `(x', y₂) ↦ e (Φ (x', f⁻¹ y₂))` is adapted to `T₂`
and has the same Haar factor. -/
theorem fiberMeasure_comp_equiv (e : E ≃L[ℝ] E₂) (he : MeasurePreserving e μ μ₂)
    (f : F ≃L[ℝ] F₂) (hf : MeasurePreserving f ν ν₂) (hT : ∀ x, T₂ (e x) = f (T x)) (y : F) :
    T₂.fiberMeasure (f y) μ₂ ν₂ = (T.fiberMeasure y μ ν).map e := by
  by_cases hTs : Surjective T
  · obtain ⟨s, hs⟩ := exists_rightInverse_iff_surjective.2 hTs
    set Φ := chart s hs
    set P : (ker T × F₂) ≃ₜ+ (ker T × F) :=
      (ContinuousAddEquiv.refl (ker T)).prodCongr f.symm.toContinuousAddEquiv
    set Ψ : (ker T × F₂) ≃ₜ+ E₂ := (P.trans Φ).trans e.toContinuousAddEquiv
    have hΨ : ∀ p, T₂ (Ψ p) = p.2 := fun p ↦ by
      change T₂ (e (T.fiberChart s hs (p.1, f.symm p.2))) = p.2
      rw [hT, T.apply_fiberChart s hs, f.apply_symm_apply]
    have hP : P.addHaarScalarFactor ((addHaar : Measure (ker T)).prod ν₂) (addHaar.prod ν) = 1 := by
      rw [ContinuousAddEquiv.addHaarScalarFactor_prodCongr,
        ContinuousAddEquiv.addHaarScalarFactor_refl, one_mul,
        show f.symm.toContinuousAddEquiv = f.toContinuousAddEquiv.symm from rfl,
        ContinuousAddEquiv.addHaarScalarFactor_symm, hf.addHaarScalarFactor_eq_one, inv_one]
    have he' : e.toContinuousAddEquiv.addHaarScalarFactor μ μ₂ = 1 :=
      MeasurePreserving.addHaarScalarFactor_eq_one he
    have hc : Ψ.addHaarScalarFactor ((addHaar : Measure (ker T)).prod ν₂) μ₂ =
        Φ.addHaarScalarFactor (addHaar.prod ν) μ := by
      rw [ContinuousAddEquiv.addHaarScalarFactor_trans μ μ₂,
        ContinuousAddEquiv.addHaarScalarFactor_trans (addHaar.prod ν) μ, hP,
        he', one_mul, mul_one]
    have hΦy : Measurable fun x : ker T ↦ Φ (x, y) :=
      (Φ.continuous.comp (Continuous.prodMk_left y)).measurable
    rw [fiberMeasure_eq μ₂ ν₂ addHaar Ψ hΨ, fiberMeasure_eq μ ν addHaar Φ
      (T.apply_fiberChart s hs), hc, Measure.map_smul _ e.continuous.aemeasurable,
      Measure.map_map e.continuous.measurable hΦy]
    congr 2
    funext x
    change e (Φ (x, f.symm (f y))) = e (Φ (x, y))
    rw [f.symm_apply_apply]
  · have hT₂ : ¬Surjective T₂ := fun h ↦ hTs fun y ↦ by
      obtain ⟨x, hx⟩ := h (f y)
      exact ⟨e.symm x, f.injective (by rw [← hT, e.apply_symm_apply, hx])⟩
    rw [fiberMeasure_of_not_surjective μ₂ ν₂ hT₂, fiberMeasure_of_not_surjective μ ν hTs,
      Measure.map_zero]

/-- **The fibre integral is invariant under measure-preserving isomorphisms which intertwine the
maps**: if `e : E ≃ E₂` and `f : F ≃ F₂` are linear, preserve the Haar measures, and
`T₂ ∘ e = f ∘ T`, then `∫ δ(T₂ x − f y) g(x) dx = ∫ δ(T x − y) g(e x) dx`
(`fiberMeasure_comp_equiv`). -/
theorem fiberIntegral_comp_equiv (e : E ≃L[ℝ] E₂) (he : MeasurePreserving e μ μ₂)
    (f : F ≃L[ℝ] F₂) (hf : MeasurePreserving f ν ν₂) (hT : ∀ x, T₂ (e x) = f (T x))
    (g : E₂ → G) (y : F) :
    T₂.fiberIntegral g (f y) μ₂ ν₂ = T.fiberIntegral (g ∘ e) y μ ν := by
  rw [fiberIntegral_def, fiberMeasure_comp_equiv μ ν μ₂ ν₂ e he f hf hT]
  exact integral_map_equiv e.toHomeomorph.toMeasurableEquiv g

end Equiv

end LinearMap
