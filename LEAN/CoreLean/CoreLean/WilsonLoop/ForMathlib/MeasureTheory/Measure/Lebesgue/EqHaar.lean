module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

@[expose] public section

/-!
# The Haar scalar factor of a linear equivalence: `|det|` and block-triangular maps

For a continuous linear automorphism `e` of a finite-dimensional real vector space and any
additive Haar measure `μ`, the Haar scalar factor of `e` relative to `μ` and `μ`
(`ContinuousAddEquiv.addHaarScalarFactor`) is `|det e|`; so is Mathlib's
`addEquivAddHaarChar e`.  The factor of a block lower-triangular equivalence
`(x, y) ↦ (e₁ x, e₂ y + f x)` between two products (`ContinuousLinearEquiv.skewProd`) is the
product of the factors of its diagonal blocks.

## Main statements

* `ContinuousLinearEquiv.coe_addHaarScalarFactor_self_eq_abs_det`.
* `ContinuousLinearEquiv.coe_addEquivAddHaarChar_eq_abs_det`.
* `ContinuousLinearEquiv.addHaarScalarFactor_skewProd`: the factor of a block lower-triangular
  equivalence is the product of the factors of the diagonal blocks.
* `Module.Basis.measurePreserving_equivFunL`,
  `Module.Basis.integral_addHaar_eq_integral_equivFun_symm`: the coordinates of a basis carry its
  Haar measure to the volume of `ι → ℝ`, so that an integral for it is an integral over the
  coordinates; `Module.Basis.eq_measure_parallelepiped_smul_addHaar`: any Haar measure is the
  multiple `μ(P_b) • b.addHaar`; `Module.Basis.integral_eq_smul_integral_equivFun_symm`,
  `integrable_iff_integrable_equivFun_symm`, `aestronglyMeasurable_iff_equivFun_symm`: the same
  for any Haar measure, up to the measure of the parallelepiped of the basis.
* `LinearIsometryEquiv.measurePreserving_addHaar`: a linear isometry of a finite-dimensional real
  normed space preserves every additive Haar measure; so its Haar scalar factor is `1`
  (`LinearIsometryEquiv.addHaarScalarFactor_self_eq_one`; for the volumes of two inner product
  spaces see `LinearIsometryEquiv.addHaarScalarFactor_eq_one`) and `|det T| = 1`
  (`LinearIsometryEquiv.abs_det`).
* `MeasureTheory.Measure.addHaar_closedBall_ae_eq_ball`: a closed ball is the open ball up to a
  null set, the `ae_eq` form of Mathlib's `Measure.addHaar_closedBall_eq_addHaar_ball`.

## Implementation notes

A Mathlib candidate, for `Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean`.  Together with the
multiplicativity of the Haar scalar factor (`ContinuousMulEquiv.haarScalarFactor_trans`,
`ContinuousMulEquiv.haarScalarFactor_prodCongr`) and `addHaarScalarFactor_skewProd` it computes the
factor of a block-triangular linear equivalence between two different spaces, as in the change of
variables of [WL] `lem:zero-coupling-family`.
-/

open MeasureTheory Measure

namespace ContinuousLinearEquiv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V]

/-- **The Haar scalar factor of a linear automorphism is `|det e|`**, for every additive Haar
measure `μ`. -/
theorem coe_addHaarScalarFactor_self_eq_abs_det (e : V ≃L[ℝ] V) (μ : Measure V)
    [μ.IsAddHaarMeasure] :
    (e.toContinuousAddEquiv.addHaarScalarFactor μ μ : ℝ) = |LinearMap.det (e : V →ₗ[ℝ] V)| := by
  have h : μ.map e.toContinuousAddEquiv.symm = ‖LinearMap.det (e : V →ₗ[ℝ] V)‖₊ • μ := by
    ext s hs
    rw [Measure.map_apply (map_continuous _).measurable hs,
      show (e.toContinuousAddEquiv.symm : V → V) = e.symm from rfl,
      addHaar_preimage_continuousLinearEquiv, symm_symm, _root_.smul_apply, nnreal_smul_coe_apply,
      ← Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm]
  rw [ContinuousAddEquiv.addHaarScalarFactor_eq_of_map_symm _ _ _ h, coe_nnNorm,
    Real.norm_eq_abs]

/-- **Mathlib's `addEquivAddHaarChar` of a linear automorphism is `|det e|`.** -/
theorem coe_addEquivAddHaarChar_eq_abs_det (e : V ≃L[ℝ] V) :
    (addEquivAddHaarChar e.toContinuousAddEquiv : ℝ) = |LinearMap.det (e : V →ₗ[ℝ] V)| := by
  rw [← ContinuousAddEquiv.addHaarScalarFactor_self_eq_addEquivAddHaarChar _ addHaar,
    coe_addHaarScalarFactor_self_eq_abs_det]

/-- **The Haar scalar factor of a block lower-triangular equivalence**
`(x, y) ↦ (e₁ x, e₂ y + f x)` is the product of the factors of its diagonal blocks `e₁`, `e₂`: the
off-diagonal block is a shear, which preserves the product of Haar measures. -/
theorem addHaarScalarFactor_skewProd {E E' F F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] [FiniteDimensional ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [MeasurableSpace F'] [BorelSpace F'] [FiniteDimensional ℝ F']
    (e₁ : E ≃L[ℝ] E') (e₂ : F ≃L[ℝ] F') (f : E →L[ℝ] F') (μ : Measure E) (μ' : Measure E')
    (ν : Measure F) (ν' : Measure F') [μ.IsAddHaarMeasure] [μ'.IsAddHaarMeasure]
    [ν.IsAddHaarMeasure] [ν'.IsAddHaarMeasure] :
    (e₁.skewProd e₂ f).toContinuousAddEquiv.addHaarScalarFactor (μ.prod ν) (μ'.prod ν') =
      e₁.toContinuousAddEquiv.addHaarScalarFactor μ μ' *
        e₂.toContinuousAddEquiv.addHaarScalarFactor ν ν' := by
  set S := ((ContinuousLinearEquiv.refl ℝ E').skewProd (ContinuousLinearEquiv.refl ℝ F')
    (f ∘L (e₁.symm : E' →L[ℝ] E))).toContinuousAddEquiv
  have hS : MeasurePreserving S (μ'.prod ν') (μ'.prod ν') :=
    (MeasurePreserving.id μ').skew_product (g := fun a b ↦ b + f (e₁.symm a))
      (by fun_prop) (ae_of_all _ fun a ↦ map_add_right_eq_self ν' _)
  have h : (e₁.skewProd e₂ f).toContinuousAddEquiv =
      (e₁.toContinuousAddEquiv.prodCongr e₂.toContinuousAddEquiv).trans S := by
    ext p <;> simp [S]
  rw [h, ContinuousAddEquiv.addHaarScalarFactor_trans (μ'.prod ν') (μ'.prod ν'),
    hS.addHaarScalarFactor_eq_one, mul_one, ContinuousAddEquiv.addHaarScalarFactor_prodCongr]

end ContinuousLinearEquiv

namespace Module.Basis

variable {V ι : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V]

/-- **The coordinates of a basis carry its Haar measure to the volume of `ι → ℝ`.** -/
theorem measurePreserving_equivFunL (b : Basis ι ℝ V) :
    MeasurePreserving b.equivFunL b.addHaar volume := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  refine ⟨b.equivFunL.continuous.measurable, ?_⟩
  classical
  rw [map_addHaar, ← addHaarMeasure_eq_volume_pi, ← parallelepiped_basisFun, ← addHaar_def]
  congr 1
  ext i j
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- **An integral for the Haar measure of a basis is an integral over its coordinates.** -/
theorem integral_addHaar_eq_integral_equivFun_symm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (b : Basis ι ℝ V) (f : V → F) :
    ∫ x, f x ∂b.addHaar = ∫ y : ι → ℝ, f (b.equivFun.symm y) := by
  rw [← b.measurePreserving_equivFunL.integral_comp b.equivFunL.toHomeomorph.measurableEmbedding]
  simp

omit [BorelSpace V] in
/-- The parallelepiped of a basis has positive measure for every additive Haar measure. -/
theorem measure_parallelepiped_pos (b : Basis ι ℝ V) (μ : Measure V) [μ.IsAddHaarMeasure] :
    0 < μ (_root_.parallelepiped b) := by
  rw [← b.coe_parallelepiped]
  exact measure_pos_of_nonempty_interior μ b.parallelepiped.interior_nonempty

omit [BorelSpace V] in
/-- The parallelepiped of a basis has finite measure for every additive Haar measure. -/
theorem measure_parallelepiped_lt_top (b : Basis ι ℝ V) (μ : Measure V) [μ.IsAddHaarMeasure] :
    μ (_root_.parallelepiped b) < ⊤ := by
  rw [← b.coe_parallelepiped]
  exact b.parallelepiped.isCompact.measure_lt_top

omit [BorelSpace V] in
/-- The parallelepiped of a basis has a positive finite measure for every additive Haar
measure. -/
theorem measureReal_parallelepiped_pos (b : Basis ι ℝ V) (μ : Measure V) [μ.IsAddHaarMeasure] :
    0 < μ.real (_root_.parallelepiped b) :=
  ENNReal.toReal_pos (b.measure_parallelepiped_pos μ).ne' (b.measure_parallelepiped_lt_top μ).ne

/-- **Every additive Haar measure is a multiple of the Haar measure of a basis**:
`μ = μ(P_b) • b.addHaar`, `P_b` the parallelepiped of `b`. -/
theorem eq_measure_parallelepiped_smul_addHaar (b : Basis ι ℝ V) (μ : Measure V)
    [μ.IsAddHaarMeasure] : μ = μ (_root_.parallelepiped b) • b.addHaar := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  rw [addHaar_def, ← coe_parallelepiped]
  exact Measure.addHaarMeasure_unique μ b.parallelepiped

/-- **An integral for any additive Haar measure `μ` is an integral over the coordinates of a
basis**, times the measure of its parallelepiped. -/
theorem integral_eq_smul_integral_equivFun_symm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (b : Basis ι ℝ V) (μ : Measure V) [μ.IsAddHaarMeasure] (f : V → F) :
    ∫ x, f x ∂μ = μ.real (_root_.parallelepiped b) • ∫ y : ι → ℝ, f (b.equivFun.symm y) := by
  conv_lhs => rw [b.eq_measure_parallelepiped_smul_addHaar μ]
  rw [integral_smul_measure, integral_addHaar_eq_integral_equivFun_symm, measureReal_def]

/-- **A function is integrable for an additive Haar measure `μ` iff it is integrable over the
coordinates of a basis.** -/
theorem integrable_iff_integrable_equivFun_symm {F : Type*} [NormedAddCommGroup F]
    (b : Basis ι ℝ V) (μ : Measure V) [μ.IsAddHaarMeasure] {f : V → F} :
    Integrable f μ ↔ Integrable (fun y : ι → ℝ ↦ f (b.equivFun.symm y)) := by
  rw [← b.measurePreserving_equivFunL.integrable_comp_emb
    b.equivFunL.toHomeomorph.measurableEmbedding, b.eq_measure_parallelepiped_smul_addHaar μ,
    integrable_smul_measure (b.measure_parallelepiped_pos μ).ne'
      (b.measure_parallelepiped_lt_top μ).ne]
  simp [Function.comp_def]

/-- **A function is a.e. strongly measurable for an additive Haar measure `μ` iff it is so over
the coordinates of a basis.** -/
theorem aestronglyMeasurable_iff_equivFun_symm {F : Type*} [TopologicalSpace F]
    (b : Basis ι ℝ V) (μ : Measure V) [μ.IsAddHaarMeasure] {f : V → F} :
    AEStronglyMeasurable f μ ↔ AEStronglyMeasurable (fun y : ι → ℝ ↦ f (b.equivFun.symm y)) := by
  have hμ : μ ≪ b.addHaar ∧ b.addHaar ≪ μ := by
    rw [b.eq_measure_parallelepiped_smul_addHaar μ]
    exact ⟨Measure.smul_absolutelyContinuous,
      Measure.absolutelyContinuous_smul (b.measure_parallelepiped_pos μ).ne'⟩
  rw [← b.measurePreserving_equivFunL.aestronglyMeasurable_comp_iff
    b.equivFunL.toHomeomorph.measurableEmbedding]
  have he : ∀ x, b.equivFun.symm (b.equivFunL x) = x := b.equivFun.symm_apply_apply
  simp only [Function.comp_def, he]
  exact ⟨fun h ↦ h.mono_ac hμ.2, fun h ↦ h.mono_ac hμ.1⟩

end Module.Basis

namespace LinearIsometryEquiv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V]

/-- **A linear isometry preserves every additive Haar measure** of a finite-dimensional real
normed space: `T` carries `μ` to a multiple `c • μ` of it, and `T` maps the unit ball onto itself,
so `c = 1`. -/
theorem measurePreserving_addHaar (T : V ≃ₗᵢ[ℝ] V) (μ : Measure V) [μ.IsAddHaarMeasure] :
    MeasurePreserving T μ μ := by
  refine ⟨T.continuous.measurable, ?_⟩
  have : (μ.map T).IsAddHaarMeasure := T.toContinuousLinearEquiv.isAddHaarMeasure_map μ
  have hc := isAddLeftInvariant_eq_smul (μ.map T) μ
  have hb : (μ.map T) (Metric.ball 0 1) = μ (Metric.ball 0 1) := by
    rw [Measure.map_apply T.continuous.measurable measurableSet_ball, T.preimage_ball, map_zero]
  rw [hc, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul,
    ENNReal.mul_eq_right (Metric.measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne,
    ENNReal.coe_eq_one] at hb
  rw [hc, hb, one_smul]

/-- **The Haar scalar factor of a linear isometry is `1`**, for every additive Haar measure `μ`. -/
theorem addHaarScalarFactor_self_eq_one (T : V ≃ₗᵢ[ℝ] V) (μ : Measure V) [μ.IsAddHaarMeasure] :
    T.toContinuousLinearEquiv.toContinuousAddEquiv.addHaarScalarFactor μ μ = 1 :=
  MeasurePreserving.addHaarScalarFactor_eq_one (T.measurePreserving_addHaar μ)

omit [MeasurableSpace V] [BorelSpace V] in
/-- **The determinant of a linear isometry has absolute value `1`**, in any finite-dimensional
real normed space. -/
theorem abs_det (T : V ≃ₗᵢ[ℝ] V) : |LinearMap.det (T.toLinearEquiv : V →ₗ[ℝ] V)| = 1 := by
  borelize V
  have h := T.toContinuousLinearEquiv.coe_addHaarScalarFactor_self_eq_abs_det addHaar
  rw [T.addHaarScalarFactor_self_eq_one, NNReal.coe_one] at h
  exact h.symm

end LinearIsometryEquiv

namespace MeasureTheory.Measure

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- In a nontrivial finite-dimensional space a closed ball is the open ball up to a null set, for
an additive Haar measure: the `ae_eq` form of `Measure.addHaar_closedBall_eq_addHaar_ball`. -/
theorem addHaar_closedBall_ae_eq_ball (x : E) (r : ℝ) : closedBall x r =ᵐ[μ] ball x r :=
  ae_eq_set.2 ⟨by rw [closedBall_sdiff_ball, addHaar_sphere],
    by rw [Set.sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]⟩

end MeasureTheory.Measure
