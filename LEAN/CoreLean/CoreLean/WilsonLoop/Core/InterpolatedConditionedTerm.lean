module

public import CoreLean.WilsonLoop.Core.DataMean
public import CoreLean.WilsonLoop.Core.ScaledActivities

/-!
# The endpoints of the interpolated data, with a mean — Supplement `def:interpolated-data`

The Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `def:interpolated-data`)
compares the fluctuation integrals of two runs through data which depend on a complex parameter
`z`.  At `z = 0` they are the data of run A; at `z = 1` they are the data of run B read in the
units of run A.  This file proves that the scaled data are data in the sense of the Core's
`def:fluctuation-data`, and identifies the conditioned term of the interpolated data at the two
endpoints when the mean is interpolated too.

## Main definitions

* `interpolatedSource`: the functional `B_z X + Q_z^c(a₀) + z Q_z^c(a₁ - a₀)` in the tilt of the
  conditioned term, for `Q_z = Q₀ + z(Q₁ - Q₀)` and `B_z = B₀ + z(B₁ - B₀)`.
* `interpolatedMean`: the mean `a₀ + z(a₁ - a₀)`, as the pair of its real and imaginary parts.
* `interpolatedCondTerm`: the conditioned term `𝖦(X)` of the interpolated data.

## Main statements

* `FluctuationData.IsData.scaled`: data at the threshold `t / x` with the constant `ε_V` give, in
  the units of the other run, data at the threshold `t` with `max(1, x⁻²) ε_V`.
  `FluctuationData.IsKernelBounded.scaled` keeps the two constants apart: only the quadratic part
  acquires the factor `x⁻²`.
* `FluctuationData.IsMeanData.scaled`, `FibrePairing.IsMean.smul`: the same for data with a mean
  and for the mean.
* `interpolatedCondTerm_zero`, `interpolatedCondTerm_one`: the values at the endpoints;
  `ConditioningOperators.IsScaled.interpolatedCondTerm_one` and `integral_interpolatedCondTerm_one`
  identify the second with the original terms of run B.
* `interpolatedSource_eq_polynomial`, `differentiable_interpolatedSource`: the source is a
  polynomial of degree at most two in `z`, hence entire.
* `map_interpolatedMean_complex`: a real linear map into a complex space, at the interpolated mean,
  is affine in `z`.
* `FibrePairing.fieldIncl_interpolatedMean`: `interpolatedMean` represents the complex mean.
* `interpolatedCondTerm_eq_condTerm`: for any conditioning operators with the form `Q_z` and the
  source `B_z`, the term is their conditioned term with the mean `interpolatedMean a₀ a₁ z`.

## Implementation notes

* The forms `Q₀`, `Q₁` and the sources `B₀`, `B₁` are independent inputs.  An affine combination of
  two sources `1_{S₀} Γ 1_{S₁} T` need not be the source of operators on the same fibre, since its
  rank can exceed that of the functions on `S₁`.
* A mean is a pair of real fields, which has no complex scalar multiplication.  The source therefore
  multiplies the functional `Q_z^c(a₁ - a₀)` by `z`, and `complexDualMap_interpolatedMean` relates
  it to the pair of real fields which represents the complex mean.
* The integrand of the interpolated data depends on `z` through the potentials.
  `interpolatedCondTerm` takes the integrand at the given `z`.
* The factor `max(1, x⁻²)` cannot be replaced by `1`: for `x < 1` a quadratic potential grows under
  the scaling.

## References

* Supplement, `def:interpolated-data` and the two paragraphs after it,
  `lem:interpolated-activities`.
* Core, `def:fluctuation-data`, `eq:data-potential-bounds`, `eq:conditioned-term`, `def:data-mean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ContinuousLinearMap

noncomputable section

/-! ### The dual map as a function of the form -/

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map `w ↦ Q^c(·, w)` is additive in the form `Q`. -/
theorem complexDualMap_add (Q Q' : E →L[ℝ] E →L[ℝ] ℂ) :
    (Q + Q').complexDualMap = Q.complexDualMap + Q'.complexDualMap := by
  refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun A ↦ ?_
  simp only [complexDualMap_apply, add_apply]
  ring

/-- The map `w ↦ Q^c(·, w)` is complex homogeneous in the form `Q`. -/
theorem complexDualMap_smul (z : ℂ) (Q : E →L[ℝ] E →L[ℝ] ℂ) :
    (z • Q).complexDualMap = z • Q.complexDualMap := by
  refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun A ↦ ?_
  simp only [complexDualMap_apply, smul_apply, smul_eq_mul]
  ring

end ContinuousLinearMap

namespace CoreLean.WilsonLoop

/-! ### The scaled data are data -/

section Seminorm

variable {F : Type*} [AddCommGroup F] [Module ℝ F] (ν : Seminorm ℝ F) {x : ℝ}

private theorem seminorm_inv_smul (hx : 0 < x) (v : F) : ν (x⁻¹ • v) = ν v / x := by
  rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hx.le), inv_mul_eq_div]

private theorem seminorm_inv_smul_lt_iff (hx : 0 < x) {v : F} {t : ℝ} :
    ν (x⁻¹ • v) < t / x ↔ ν v < t := by
  rw [seminorm_inv_smul ν hx, div_lt_div_iff_of_pos_right hx]

private theorem le_seminorm_inv_smul_iff (hx : 0 < x) {v : F} {t : ℝ} :
    t / x ≤ ν (x⁻¹ • v) ↔ t ≤ ν v := by
  rw [seminorm_inv_smul ν hx, div_le_div_iff_of_pos_right hx]

end Seminorm

namespace FluctuationData

variable {T F P ι 𝔊 : Type*} {E : 𝔊 → Type*} [AddCommGroup F] [Module ℝ F]
  {D : FluctuationData T F P ι 𝔊 E} {Y : DomainGeometry T ι} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV εQ t x : ℝ}

/-- **The bounds of the scaled potentials** (Supplement, `def:interpolated-data`; Core,
`eq:data-potential-bounds`), with separate constants: the kernel of the quadratic part of
`𝐕(Y; λ, A / x)` acquires the factor `x⁻²`, and the bound of the remainder is unchanged. -/
theorem IsKernelBounded.scaled (h : D.IsKernelBounded Y ν 𝓛 κ E₀ εV εQ (t / x)) (hx : 0 < x) :
    (D.scaled x).IsKernelBounded Y ν 𝓛 κ E₀ εV (x⁻¹ ^ 2 * εQ) t := by
  intro y l hl A hA
  obtain ⟨K, hK, hV⟩ := h y l hl (x⁻¹ • A) fun b hb ↦ (seminorm_inv_smul_lt_iff ν hx).2 (hA b hb)
  refine ⟨fun b b' ↦ x⁻¹ ^ 2 • K b b', fun b b' X X' ↦ ?_, ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hK b b' X X') (sq_nonneg _)).trans_eq (by ring)
  · have hsmul (b b' : T) :
        (x⁻¹ ^ 2 • K b b') (A b) (A b') = K b b' ((x⁻¹ • A) b) ((x⁻¹ • A) b') := by
      simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_smul, sq]
    simpa only [scaled_potential, hsmul] using hV

variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] [∀ i, MeasurableSpace (E i)]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [MeasurableSpace F] [MeasurableConstSMul ℝ F]

/-- **The scaled data are data** (Supplement, `def:interpolated-data`; Core,
`def:fluctuation-data`): if the data of run B have the threshold `t / x`, `x > 0`, and the constants
`(κ, E₀, ε_V)`, the scaled data have the threshold `t` and the constants
`(κ, E₀, max(1, x⁻²) ε_V)`.  See `IsKernelBounded.scaled` for the separate constants of the
quadratic part and the remainder. -/
theorem IsData.scaled (hD : D.IsData Y ν 𝓛 κ E₀ εV (t / x)) (hx : 0 < x) (hE₀ : 0 ≤ E₀) :
    (D.scaled x).IsData Y ν 𝓛 κ E₀ (max 1 (x⁻¹ ^ 2) * εV) t where
  εV_nonneg := mul_nonneg (zero_le_one.trans (le_max_left _ _)) hD.εV_nonneg
  measurable_cutoff b := (hD.measurable_cutoff b).comp (measurable_const_smul x⁻¹)
  cutoff_mem_Icc b X := hD.cutoff_mem_Icc b (x⁻¹ • X)
  cutoff_eq_one b X hX := hD.cutoff_eq_one b _ <| by
    rwa [div_right_comm, seminorm_inv_smul_lt_iff ν hx]
  cutoff_eq_zero b X hX := hD.cutoff_eq_zero b _ ((le_seminorm_inv_smul_iff ν hx).2 hX)
  measurable_potential y l hl := (hD.measurable_potential y l hl).comp (measurable_const_smul x⁻¹)
  potential_congr y l A A' hA := hD.potential_congr y l _ _ fun b hb ↦ by
    rw [Pi.smul_apply, Pi.smul_apply, hA b hb]
  differentiableOn_potential y A hA := hD.differentiableOn_potential y _ fun b hb ↦
    (seminorm_inv_smul_lt_iff ν hx).2 (hA b hb)
  potential_decomposition := (hD.isKernelBounded.scaled hx).mono hE₀
    (le_mul_of_one_le_left hD.εV_nonneg (le_max_left _ _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hD.εV_nonneg)
  measurable_marked G l hl := (hD.measurable_marked G l hl).comp (measurable_const_smul x⁻¹)
  marked_congr G l A A' hA := hD.marked_congr G l _ _ fun b hb ↦ by
    rw [Pi.smul_apply, Pi.smul_apply, hA b hb]
  differentiableOn_marked G A hA := hD.differentiableOn_marked G _ fun b hb ↦
    (seminorm_inv_smul_lt_iff ν hx).2 (hA b hb)
  bounded_marked G := (hD.bounded_marked G).imp fun _ hC l hl A hA ↦ hC l hl _ fun b hb ↦
    (seminorm_inv_smul_lt_iff ν hx).2 (hA b hb)

/-- **The scaled data of data with a mean** are data with a mean (Supplement,
`def:interpolated-data`, the version with a mean; Core, `def:data-mean`): the cut-offs keep their
sharp threshold, and the potentials and marked factors are controlled up to `5/3 t`. -/
theorem IsMeanData.scaled (hD : D.IsMeanData Y ν 𝓛 κ E₀ εV (t / x)) (hx : 0 < x) (hE₀ : 0 ≤ E₀) :
    (D.scaled x).IsMeanData Y ν 𝓛 κ E₀ (max 1 (x⁻¹ ^ 2) * εV) t where
  isData_five_thirds := by
    have h := hD.isData_five_thirds
    rw [← mul_div_assoc] at h
    exact h.scaled hx hE₀
  cutoff_eq_one_of_lt b X hX :=
    hD.cutoff_eq_one_of_lt b _ ((seminorm_inv_smul_lt_iff ν hx).2 hX)
  cutoff_eq_zero b X hX := hD.cutoff_eq_zero b _ ((le_seminorm_inv_smul_iff ν hx).2 hX)

end FluctuationData

/-- **The mean of the scaled data** (Supplement, `def:interpolated-data`; Core, `def:data-mean`): if
`ã` is a mean at the threshold `t / x`, then `x ã` is a mean at the threshold `t`, and the bound of
the imaginary part is multiplied by `x`. -/
theorem FibrePairing.IsMean.smul {T F W P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup P] [NormedSpace ℂ P]
    [Finite T] {c : FibrePairing F W} {ν : Seminorm ℝ F} {𝓛 : Set P} {t ηm x : ℝ}
    {a : P → (T → F) × (T → F)} (h : c.IsMean ν 𝓛 (t / x) ηm a) (hx : 0 < x) :
    c.IsMean ν 𝓛 t (x * ηm) fun l ↦ x • a l where
  re_le l hl b := by
    have hb := mul_le_mul_of_nonneg_left (h.re_le l hl b) hx.le
    rw [Prod.smul_fst, Pi.smul_apply, map_smul_eq_mul, Real.norm_of_nonneg hx.le]
    exact hb.trans_eq (by field_simp)
  im_le l hl b := by
    rw [Prod.smul_snd, Pi.smul_apply, map_smul_eq_mul, Real.norm_of_nonneg hx.le]
    exact mul_le_mul_of_nonneg_left (h.im_le l hl b) hx.le
  differentiableOn := by
    have e (l : P) : c.fieldIncl (x • a l).1 + Complex.I • c.fieldIncl (x • a l).2 =
        (x : ℂ) • (c.fieldIncl (a l).1 + Complex.I • c.fieldIncl (a l).2) := by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, Complex.coe_smul,
        smul_comm x Complex.I]
    simp only [e]
    have := Fintype.ofFinite T
    exact h.differentiableOn.const_smul (x : ℂ)

/-! ### The interpolated mean -/

section Mean

variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']

/-- **The interpolated mean** `a₀ + z(a₁ - a₀)` (Supplement, `def:interpolated-data`, the version
with a mean), for complex means given as the pairs of their real and imaginary parts. -/
def interpolatedMean (a₀ a₁ : V × V) (z : ℂ) : V × V :=
  a₀ + (z.re • (a₁ - a₀).1 - z.im • (a₁ - a₀).2, z.re • (a₁ - a₀).2 + z.im • (a₁ - a₀).1)

@[simp]
theorem interpolatedMean_zero (a₀ a₁ : V × V) : interpolatedMean a₀ a₁ 0 = a₀ := by
  simp [interpolatedMean]

@[simp]
theorem interpolatedMean_one (a₀ a₁ : V × V) : interpolatedMean a₀ a₁ 1 = a₁ := by
  ext <;> simp [interpolatedMean]

@[simp]
theorem interpolatedMean_self (a : V × V) (z : ℂ) : interpolatedMean a a z = a := by
  simp [interpolatedMean]

/-- A real linear map, for instance the restriction to the integrated bonds, commutes with the
interpolation of the mean. -/
theorem map_interpolatedMean (f : V →ₗ[ℝ] V') (a₀ a₁ : V × V) (z : ℂ) :
    Prod.map f f (interpolatedMean a₀ a₁ z) =
      interpolatedMean (Prod.map f f a₀) (Prod.map f f a₁) z := by
  ext <;> simp [interpolatedMean]

/-- **A real linear map at the interpolated mean is affine in `z`** (Supplement,
`def:interpolated-data`): for a real linear map `f` into a complex space, the complex vector
`f μ + i f μ'` of the pair `(μ, μ') = interpolatedMean a₀ a₁ z` is its value at `a₀` plus `z` times
its value at `a₁ - a₀`.  The source of `f` needs no complex structure. -/
theorem map_interpolatedMean_complex {W : Type*} [AddCommGroup W] [Module ℝ W] [Module ℂ W]
    [IsScalarTower ℝ ℂ W] (f : V →ₗ[ℝ] W) (a₀ a₁ : V × V) (z : ℂ) :
    f (interpolatedMean a₀ a₁ z).1 + Complex.I • f (interpolatedMean a₀ a₁ z).2 =
      (f a₀.1 + Complex.I • f a₀.2) + z • (f (a₁ - a₀).1 + Complex.I • f (a₁ - a₀).2) := by
  have hsmul (r : ℝ) (w : W) : r • w = (r : ℂ) • w := (algebraMap_smul ℂ r w).symm
  rw [interpolatedMean]
  generalize a₁ - a₀ = d
  simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub, map_smul, hsmul]
  linear_combination (norm := module) (Complex.re_add_im z) • f d.1 +
    (Complex.I * Complex.re_add_im z - (z.im : ℂ) * Complex.I_sq) • f d.2

end Mean

/-- **The pair `interpolatedMean` represents the complex mean** `ã₀ + z(ã₁ - ã₀)` (Supplement,
`def:interpolated-data`), with `ã = incl μ + i incl μ'` for the pair `(μ, μ')` as in the Core's
`def:data-mean` (`FibrePairing.IsMean`). -/
theorem FibrePairing.fieldIncl_interpolatedMean {T F W : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℂ W] (c : FibrePairing F W)
    (a₀ a₁ : (T → F) × (T → F)) (z : ℂ) :
    c.fieldIncl (interpolatedMean a₀ a₁ z).1 +
        Complex.I • c.fieldIncl (interpolatedMean a₀ a₁ z).2 =
      (c.fieldIncl a₀.1 + Complex.I • c.fieldIncl a₀.2) +
        z • (c.fieldIncl (a₁ - a₀).1 + Complex.I • c.fieldIncl (a₁ - a₀).2) :=
  map_interpolatedMean_complex c.fieldIncl.toLinearMap a₀ a₁ z

/-! ### The interpolated source -/

section Source

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The dual map of a form at the interpolated mean is affine in `z`: the pair `interpolatedMean`
represents the complex mean `a₀ + z(a₁ - a₀)`. -/
theorem complexDualMap_interpolatedMean (Q : E →L[ℝ] E →L[ℝ] ℂ) (a₀ a₁ : E × E) (z : ℂ) :
    Q.complexDualMap (interpolatedMean a₀ a₁ z) =
      Q.complexDualMap a₀ + z • Q.complexDualMap (a₁ - a₀) := by
  ext A
  simpa only [complexDualMap_apply, add_apply, smul_apply, smul_eq_mul, coe_coe] using
    map_interpolatedMean_complex (Q A : E →ₗ[ℝ] ℂ) a₀ a₁ z

variable (Q₀ Q₁ : E →L[ℝ] E →L[ℝ] ℂ) (B₀ B₁ : V →L[ℝ] E →L[ℝ] ℂ) (a₀ a₁ : E × E) (X : V)

/-- **The interpolated source** (Supplement, `def:interpolated-data`; Core, `eq:conditioned-term`
and `def:data-mean`(ii)): the functional `B_z X + Q_z^c(a₀) + z Q_z^c(a₁ - a₀)` for
`Q_z = Q₀ + z(Q₁ - Q₀)` and `B_z = B₀ + z(B₁ - B₀)`.  The forms and the sources need not come from
conditioning operators. -/
def interpolatedSource (z : ℂ) : E →L[ℝ] ℂ :=
  (B₀ + z • (B₁ - B₀)) X + (Q₀ + z • (Q₁ - Q₀)).complexDualMap a₀ +
    z • (Q₀ + z • (Q₁ - Q₀)).complexDualMap (a₁ - a₀)

/-- The interpolated source is `B_z X + Q_z^c(a_z)`, with the interpolated mean `a_z`. -/
theorem interpolatedSource_eq_add_complexDualMap (z : ℂ) :
    interpolatedSource Q₀ Q₁ B₀ B₁ a₀ a₁ X z =
      (B₀ + z • (B₁ - B₀)) X +
        (Q₀ + z • (Q₁ - Q₀)).complexDualMap (interpolatedMean a₀ a₁ z) := by
  rw [interpolatedSource, complexDualMap_interpolatedMean, add_assoc]

@[simp]
theorem interpolatedSource_zero :
    interpolatedSource Q₀ Q₁ B₀ B₁ a₀ a₁ X 0 = B₀ X + Q₀.complexDualMap a₀ := by
  simp [interpolatedSource]

@[simp]
theorem interpolatedSource_one :
    interpolatedSource Q₀ Q₁ B₀ B₁ a₀ a₁ X 1 = B₁ X + Q₁.complexDualMap a₁ := by
  simp [interpolatedSource_eq_add_complexDualMap]

/-- **The interpolated source is a polynomial of degree at most two in `z`** (Supplement,
`def:interpolated-data`); the quadratic term is `(Q₁ - Q₀)^c(a₁ - a₀)`, which vanishes when the mean
or the form is not interpolated. -/
theorem interpolatedSource_eq_polynomial (z : ℂ) :
    interpolatedSource Q₀ Q₁ B₀ B₁ a₀ a₁ X z =
      (B₀ X + Q₀.complexDualMap a₀) +
        z • ((B₁ - B₀) X + (Q₁ - Q₀).complexDualMap a₀ + Q₀.complexDualMap (a₁ - a₀)) +
          z ^ 2 • (Q₁ - Q₀).complexDualMap (a₁ - a₀) := by
  simp only [interpolatedSource, complexDualMap_add, complexDualMap_smul, add_apply, smul_apply]
  module

/-- **The interpolated source is entire in `z`** (Supplement, `def:interpolated-data`: "this gives
holomorphic dependence without translating a cut-off"). -/
@[fun_prop]
theorem differentiable_interpolatedSource :
    Differentiable ℂ (interpolatedSource Q₀ Q₁ B₀ B₁ a₀ a₁ X) := by
  rw [funext (interpolatedSource_eq_polynomial Q₀ Q₁ B₀ B₁ a₀ a₁ X)]
  fun_prop

end Source

/-! ### The conditioned term of the interpolated data -/

section CondTerm

variable {T F E' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {S : Finset T}

/-- **The conditioned term of the interpolated data** (Supplement, `def:interpolated-data`: `Q_z`
and `B_z` in the place of `Q(s)` and `B(s)` in the Core's `eq:conditioned-term`), with the mean
interpolated from `a₀` to `a₁`.  `Φ` is the integrand at the given `z`. -/
def interpolatedCondTerm [Fintype T] (Q₀ Q₁ : (S → F) →L[ℝ] (S → F) →L[ℝ] ℂ)
    (B₀ B₁ : (T → F) →L[ℝ] (S → F) →L[ℝ] ℂ) (a₀ a₁ : (S → F) × (S → F)) (Φ : (S → F) → E')
    (X : T → F) (z : ℂ) : E' :=
  complexGaussianTiltedIntegral volume (Q₀ + z • (Q₁ - Q₀))
    (interpolatedSource Q₀ Q₁ B₀ B₁ a₀ a₁ X z) Φ

variable [Fintype T] [DecidableEq T] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} (a₀ a₁ : (S → F) × (S → F)) (Φ : (S → F) → E') (X : T → F)

/-- **The interpolated term as a conditioned term**: if conditioning operators, possibly over
another fibre, have the form `Q_z` and the source `B_z`, the interpolated term is their conditioned
term with the mean `interpolatedMean a₀ a₁ z`. -/
theorem interpolatedCondTerm_eq_condTerm {Q₀ Q₁ : (S → F) →L[ℝ] (S → F) →L[ℝ] ℂ}
    {B₀ B₁ : (T → F) →L[ℝ] (S → F) →L[ℝ] ℂ} {O : ConditioningOperators T W} {z : ℂ}
    (hQ : O.condForm c S = Q₀ + z • (Q₁ - Q₀)) (hB : O.source c S = B₀ + z • (B₁ - B₀)) :
    interpolatedCondTerm Q₀ Q₁ B₀ B₁ a₀ a₁ Φ X z =
      O.condTerm c S (interpolatedMean a₀ a₁ z) Φ X := by
  rw [interpolatedCondTerm, interpolatedSource_eq_add_complexDualMap,
    ConditioningOperators.condTerm_def, hQ, hB]

/-- **At `z = 0` the interpolated term is that of run A** (Supplement, after
`def:interpolated-data`), for any form and source at the other endpoint. -/
@[simp]
theorem interpolatedCondTerm_zero (O₀ : ConditioningOperators T W)
    (Q₁ : (S → F) →L[ℝ] (S → F) →L[ℝ] ℂ) (B₁ : (T → F) →L[ℝ] (S → F) →L[ℝ] ℂ) :
    interpolatedCondTerm (O₀.condForm c S) Q₁ (O₀.source c S) B₁ a₀ a₁ Φ X 0 =
      O₀.condTerm c S a₀ Φ X := by
  rw [interpolatedCondTerm_eq_condTerm (O := O₀) (c := c) a₀ a₁ Φ X (by simp) (by simp),
    interpolatedMean_zero]

/-- **At `z = 1` the interpolated term is that of the operators at the second endpoint**
(Supplement, after `def:interpolated-data`), for any form and source at the first. -/
@[simp]
theorem interpolatedCondTerm_one (Q₀ : (S → F) →L[ℝ] (S → F) →L[ℝ] ℂ)
    (B₀ : (T → F) →L[ℝ] (S → F) →L[ℝ] ℂ) (O₁ : ConditioningOperators T W) :
    interpolatedCondTerm Q₀ (O₁.condForm c S) B₀ (O₁.source c S) a₀ a₁ Φ X 1 =
      O₁.condTerm c S a₁ Φ X := by
  rw [interpolatedCondTerm_eq_condTerm (O := O₁) (c := c) a₀ a₁ Φ X (by simp) (by simp),
    interpolatedMean_one]

namespace ConditioningOperators.IsScaled

variable {O O' : ConditioningOperators T W} {x : ℝ}

/-- **At `z = 1` the interpolated term is that of run B** (Supplement, the substitution
`A = A' / x` after `def:interpolated-data`): the second endpoint has the scaled operators, the mean
`x a` and the integrand `A ↦ Φ(A / x)`, and its term is the original one, with the mean `a`. -/
theorem interpolatedCondTerm_one (h : O.IsScaled c S O' x) (hx : x ≠ 0)
    (Q₀ : (S → F) →L[ℝ] (S → F) →L[ℝ] ℂ) (B₀ : (T → F) →L[ℝ] (S → F) →L[ℝ] ℂ)
    (a : (S → F) × (S → F)) :
    interpolatedCondTerm Q₀ (O'.condForm c S) B₀ (O'.source c S) a₀ (x • a)
      (fun A ↦ Φ (x⁻¹ • A)) X 1 = O.condTerm c S a Φ X := by
  rw [WilsonLoop.interpolatedCondTerm_one, h.condTerm_eq hx]

/-- The integral over the outer Gaussian field of the interpolated term at `z = 1` is the integral
`f(Z₀; s)` of run B (Supplement, after `def:interpolated-data`; Core,
`def:fluctuation-activities`(iv)). -/
theorem integral_interpolatedCondTerm_one (h : O.IsScaled c S O' x) (hx : x ≠ 0)
    (Q₀ : (S → F) →L[ℝ] (S → F) →L[ℝ] ℂ) (B₀ : (T → F) →L[ℝ] (S → F) →L[ℝ] ℂ)
    (a : (S → F) × (S → F)) :
    ∫ X, interpolatedCondTerm Q₀ (O'.condForm c S) B₀ (O'.source c S) a₀ (x • a)
      (fun A ↦ Φ (x⁻¹ • A)) (WithLp.ofLp X) 1 ∂stdGaussian (PiLp 2 fun _ : T ↦ F) =
      O.condIntegral c S a Φ := by
  simp only [h.interpolatedCondTerm_one a₀ Φ _ hx, condIntegral_def]

end ConditioningOperators.IsScaled

end CondTerm

end CoreLean.WilsonLoop
