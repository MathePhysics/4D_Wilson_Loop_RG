module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Normed.Group.BallSphere
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Polar coordinates for an additive Haar measure, and integrals over spherical shells

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E` of dimension
`d`, and `σ = μ.toSphere` the induced measure on the unit sphere, of total mass
`σ(S) = d · μ(B(0, 1))` (`MeasureTheory.Measure.toSphere_apply_univ`).  Mathlib proves that
`x ↦ (x / ‖x‖, ‖x‖)` carries `μ` on `E ∖ {0}` to `σ ⊗ r^{d-1} dr`
(`MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd`), and integrates radial
functions with it (`MeasureTheory.integral_fun_norm_addHaar`).  This file turns it into the polar
coordinate formula for arbitrary integrands and into closed forms for integrals over
*spherical shells* `{x | ‖x‖ ∈ I}`, `I ⊆ (0, ∞)`, and proves that `σ` is invariant under the
linear isometries and the antipodal map.

## Main statements

* `MeasureTheory.Measure.integral_volumeIoiPow`: `∫ g d(r^n dr) = ∫_{r > 0} r^n g(r) dr`.
* `MeasureTheory.integrable_iff_integrable_prod_toSphere`,
  `MeasureTheory.integral_eq_integral_prod_toSphere`: integrability and integrals in polar
  coordinates, `∫ f dμ = ∫ f(r ω) d(σ ⊗ r^{d-1} dr)` for every `f`.
* `MeasureTheory.integral_eq_integral_toSphere_integral_Ioi`: the polar coordinate formula
  `∫ f dμ = ∫_S ∫_{r > 0} r^{d-1} f(r ω) dr dσ(ω)` for integrable `f`.
* `MeasureTheory.quasiMeasurePreserving_norm`, `MeasureTheory.preimage_norm_ae_eq`: the image of
  `μ` under the norm is absolutely continuous, so shells over a.e.-equal sets of radii are
  a.e. equal (`Ioo`, `Ioc`, `Icc` shells give the same integrals).
* `MeasureTheory.setIntegral_preimage_norm_of_smul`: if `f(r ω) = g(r) h(ω)` on the shell, then
  `∫_{‖x‖ ∈ I} f dμ = (∫_I r^{d-1} g(r) dr) · ∫_S h dσ`, with no integrability hypothesis;
  `MeasureTheory.setIntegral_preimage_norm_of_homogeneous`: `f` homogeneous of degree `k`.
* `MeasureTheory.setIntegral_preimage_norm_Ioc_of_homogeneous_neg_finrank` (and the `Ioo` form):
  for `f` homogeneous of degree `-d`, `∫_{a < ‖x‖ ≤ b} f dμ = log(b / a) · ∫_S f dσ`;
  `MeasureTheory.setIntegral_preimage_norm_Ioc_inv_norm_pow_smul_of_homogeneous`: for `g`
  homogeneous of degree `n`, `∫_{a < ‖x‖ ≤ b} ‖x‖^{-(d+n)} g dμ = log(b / a) · ∫_S g dσ`.
* `MeasureTheory.setIntegral_preimage_norm_fun_norm`: radial integrands on a shell,
  `∫_{‖x‖ ∈ I} f(‖x‖) dμ = σ(S) · ∫_I r^{d-1} f(r) dr`; and the powers of the norm,
  `MeasureTheory.setIntegral_preimage_norm_Ioc_rpow`,
  `MeasureTheory.setIntegral_preimage_norm_Ioo_rpow` (`p ≠ -d`),
  `MeasureTheory.setIntegral_preimage_norm_Ioc_rpow_neg_finrank` (`p = -d`, the logarithm),
  `MeasureTheory.setIntegral_preimage_norm_Ioi_rpow` (`p < -d`),
  `MeasureTheory.setIntegral_ball_norm_rpow` and `MeasureTheory.integrableOn_ball_norm_rpow`
  (`p > -d`); `MeasureTheory.integrableOn_preimage_norm_Ioi_rpow`: integrability outside a ball
  (`p < -d`).
* `MeasureTheory.setIntegral_closedBall_norm_rpow`: the integral of `‖x‖^p` over a closed ball;
  the integrability is Mathlib's `locallyIntegrable_of_norm_le_rpow`;
  `MeasureTheory.setIntegral_closedBall_norm_add_rpow_le`,
  `MeasureTheory.integrableOn_closedBall_norm_add_rpow`: the integral of a translate, and its
  integrability.
* `LinearIsometryEquiv.measurePreserving_toSphere`,
  `MeasureTheory.integral_toSphere_comp_linearIsometryEquiv`: a linear isometry equivalence that
  preserves `μ` (for instance any linear isometry of `E`, `μ` additive Haar) preserves `σ`.
* `MeasureTheory.Measure.toSphere.instIsNegInvariant`,
  `MeasureTheory.integral_toSphere_comp_neg`, `MeasureTheory.integral_toSphere_eq_zero_of_odd`:
  `σ` is invariant under `ω ↦ -ω`, and odd functions have integral `0`.
* `MeasureTheory.integrableOn_preimage_norm_of_continuousOn`: a function continuous away from `0`
  is integrable on every shell `{a ≤ ‖x‖ ≤ b}`, `a > 0`; `..._of_continuousOn_Icc`: a function
  continuous on the closed shell is integrable on it.
* `Continuous.integrable_toSphere`: continuous functions on the sphere are `σ`-integrable.

## Implementation notes

A Mathlib candidate, for `Mathlib/MeasureTheory/Constructions/HaarToSphere.lean`.  The shell
formulas are stated for a measurable set of radii `I ⊆ (0, ∞)`, so they need neither
`Nontrivial E` nor an integrability hypothesis: if `f` is not integrable on the shell then both
sides vanish.  The homogeneity hypotheses are asked only for the radii of the shell.

## References

* Balaban supplement, `lem:infrared`: the inner ball `∫_{|ℓ| < r} |ℓ|^{-2} d⁴ℓ = π² r²`, the
  annulus and outer integrals of `|ℓ|^{-3}`, `|ℓ|^{-5}` and `|ℓ|^{-6}`, and the integral of the
  homogeneous function `f₂(·, ξ)` of degree `-4` over the open annulus `2|ξ| < |ℓ| < π/2`,
  `ln(π / (4|ξ|)) ∫_{S³} f₂(ω, ξ) dσ(ω)`.
-/

@[expose] public section

open Set Metric MeasureTheory Measure Real
open scoped Pointwise

local notation "dim" => Module.finrank ℝ

noncomputable section

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Measure

/-- The integral against `volumeIoiPow n`, the measure `r ^ n dr` on `(0, ∞)`. -/
theorem integral_volumeIoiPow (n : ℕ) (g : ℝ → F) :
    ∫ r, g r ∂volumeIoiPow n = ∫ r in Ioi (0 : ℝ), r ^ n • g r := by
  simp only [volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul, integral_subtype_comap measurableSet_Ioi
    fun r ↦ Real.toNNReal (r ^ n) • g r, setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_]
  · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hr) _)]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

end Measure

variable [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ F] in
/-- **A continuous function on the unit sphere is integrable** for `μ.toSphere`, a finite measure
on a compact space. -/
theorem _root_.Continuous.integrable_toSphere {g : sphere (0 : E) 1 → F} (hg : Continuous g) :
    Integrable g μ.toSphere :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

omit [NormedSpace ℝ F] in
/-- **Integrability in polar coordinates**: on a nontrivial space, `f` is `μ`-integrable iff
`(ω, r) ↦ f (r • ω)` is integrable for `μ.toSphere ⊗ r^{d-1} dr`.  This is the general form of
`MeasureTheory.integrable_fun_norm_addHaar`. -/
theorem integrable_iff_integrable_prod_toSphere [Nontrivial E] {f : E → F} :
    Integrable f μ ↔ Integrable (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ f (p.2.1 • (p.1 : E)))
      (μ.toSphere.prod (volumeIoiPow (dim E - 1))) := by
  rw [← μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
      (Homeomorph.measurableEmbedding _), ← restrict_compl_singleton (μ := μ) 0,
    ← IntegrableOn, integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl,
    restrict_compl_singleton]
  refine integrable_congr (.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply]
  rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply]

/-- **Polar coordinates**, product form: an additive Haar measure `μ` on a nontrivial
finite-dimensional space is the image of `μ.toSphere ⊗ r^{d-1} dr` under `(ω, r) ↦ r • ω`.  No
integrability hypothesis is needed: both sides are integrals of the same function, transported by
a measurable equivalence. -/
theorem integral_eq_integral_prod_toSphere [Nontrivial E] (f : E → F) :
    ∫ x, f x ∂μ =
      ∫ p, f (p.2.1 • (p.1 : E)) ∂μ.toSphere.prod (volumeIoiPow (dim E - 1)) := by
  calc ∫ x, f x ∂μ = ∫ x : ({0}ᶜ : Set E), f x ∂(μ.comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = _ := by
        rw [← μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _)]
        congr 1 with x
        rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply]

/-- **Polar coordinates**: for an integrable `f` on a nontrivial finite-dimensional space,
`∫ f dμ = ∫_S ∫_{r > 0} r^{d-1} f(r ω) dr dσ(ω)` with `σ = μ.toSphere`. -/
theorem integral_eq_integral_toSphere_integral_Ioi [Nontrivial E] {f : E → F}
    (hf : Integrable f μ) :
    ∫ x, f x ∂μ =
      ∫ ω, (∫ r in Ioi (0 : ℝ), r ^ (dim E - 1) • f (r • (ω : E))) ∂μ.toSphere := by
  rw [integral_eq_integral_prod_toSphere,
    integral_prod _ ((integrable_iff_integrable_prod_toSphere μ).1 hf)]
  congr 1 with ω
  exact integral_volumeIoiPow (dim E - 1) fun r ↦ f (r • (ω : E))

/-- **The norm is quasi-measure-preserving** from an additive Haar measure on a nontrivial space
to the Lebesgue measure: the image of `μ` under `‖·‖` has the density `σ(S) r^{d-1}` on
`(0, ∞)`. -/
theorem quasiMeasurePreserving_norm [Nontrivial E] :
    QuasiMeasurePreserving (fun x : E ↦ ‖x‖) μ volume := by
  refine ⟨measurable_norm.aemeasurable, AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  have hν : volumeIoiPow (dim E - 1) (Subtype.val ⁻¹' s) = 0 :=
    withDensity_absolutelyContinuous _ _ <| by
      rw [comap_subtype_coe_apply measurableSet_Ioi, image_preimage_eq_inter_range,
        Subtype.range_coe]
      exact measure_mono_null inter_subset_left hs0
  have hpre : ((↑) : ({0}ᶜ : Set E) → E) ⁻¹' (norm ⁻¹' s) =
      homeomorphUnitSphereProd E ⁻¹' (univ ×ˢ (Subtype.val ⁻¹' s)) := by
    ext x
    simp
  rw [map_apply measurable_norm hs, ← restrict_compl_singleton (μ := μ) 0,
    Measure.restrict_apply (measurable_norm hs), ← Subtype.range_coe (s := ({0}ᶜ : Set E)),
    ← image_preimage_eq_inter_range,
    ← comap_subtype_coe_apply (measurableSet_singleton _).compl, hpre,
    μ.measurePreserving_homeomorphUnitSphereProd.measure_preimage
      (MeasurableSet.univ.prod (measurable_subtype_coe hs)).nullMeasurableSet,
    prod_prod, hν, mul_zero]

/-- **Shells over a.e.-equal sets of radii are a.e. equal**: if `I =ᵐ J` for the Lebesgue measure,
then `{‖x‖ ∈ I} =ᵐ {‖x‖ ∈ J}` for `μ`.  For instance the shells `a < ‖x‖ < b`, `a < ‖x‖ ≤ b` and
`a ≤ ‖x‖ ≤ b` have the same integrals (`MeasureTheory.setIntegral_congr_set`). -/
theorem preimage_norm_ae_eq [Nontrivial E] {I J : Set ℝ} (h : I =ᵐ[volume] J) :
    (norm ⁻¹' I : Set E) =ᵐ[μ] norm ⁻¹' J :=
  (quasiMeasurePreserving_norm μ).preimage_ae_eq h

/-- On a trivial space, a shell `{x | ‖x‖ ∈ I}` with `I ⊆ (0, ∞)` is empty. -/
private theorem preimage_norm_eq_empty {E : Type*} [SeminormedAddCommGroup E] [Subsingleton E]
    {I : Set ℝ} (hI₀ : I ⊆ Ioi 0) : (norm ⁻¹' I : Set E) = ∅ :=
  eq_empty_of_forall_notMem fun x hx ↦ by
    simpa [Subsingleton.elim x 0] using hI₀ (mem_preimage.1 hx)

/-- **Integrals over a spherical shell of separated integrands.**  If `f (r • ω) = g r • h ω` for
`ω` on the unit sphere and `r` in a measurable set `I ⊆ (0, ∞)`, then
`∫_{‖x‖ ∈ I} f dμ = (∫_I r^{d-1} g(r) dr) • ∫_S h dσ`, `σ = μ.toSphere`.  There is no
integrability hypothesis: the product structure makes both sides vanish together. -/
theorem setIntegral_preimage_norm_of_smul {I : Set ℝ} (hI : MeasurableSet I) (hI₀ : I ⊆ Ioi 0)
    {f h : E → F} {g : ℝ → ℝ} (hfgh : ∀ ω ∈ sphere (0 : E) 1, ∀ r ∈ I, f (r • ω) = g r • h ω) :
    ∫ x in norm ⁻¹' I, f x ∂μ =
      (∫ r in I, r ^ (dim E - 1) * g r) • ∫ ω, h ω ∂μ.toSphere := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [preimage_norm_eq_empty hI₀, (Measure.toSphere_eq_zero_iff μ).2 hE]
  have hsep : ∀ p : sphere (0 : E) 1 × Ioi (0 : ℝ),
      (norm ⁻¹' I).indicator f (p.2.1 • (p.1 : E)) = I.indicator g p.2.1 • h p.1 := by
    rintro ⟨⟨ω, hω⟩, r, hr₀⟩
    have hnorm : ‖r • ω‖ = r := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 hω, mul_one, norm_of_nonneg (le_of_lt hr₀)]
    by_cases hr : r ∈ I
    · simp [indicator_of_mem (show r • ω ∈ norm ⁻¹' I by simpa [hnorm]) f, hr, hfgh ω hω r hr]
    · simp [indicator_of_notMem (show r • ω ∉ norm ⁻¹' I by simpa [hnorm]) f, hr]
  rw [← integral_indicator (measurable_norm hI), integral_eq_integral_prod_toSphere]
  simp_rw [hsep]
  rw [← integral_prod_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [integral_prod_smul (fun r : Ioi (0 : ℝ) ↦ I.indicator g r)
      (fun ω : sphere (0 : E) 1 ↦ h ω), Measure.integral_volumeIoiPow,
    setIntegral_congr_fun measurableSet_Ioi (g := I.indicator fun r ↦ r ^ (dim E - 1) * g r)
      fun r _ ↦ ?_, setIntegral_indicator hI, inter_eq_right.2 hI₀]
  by_cases hr : r ∈ I <;> simp [hr]

/-- **Integrals of homogeneous functions over a spherical shell.**  If `f` is homogeneous of
degree `k ∈ ℝ` along the rays, `f (r • ω) = r ^ k • f ω`, then
`∫_{‖x‖ ∈ I} f dμ = (∫_I r^{d-1} r^k dr) • ∫_S f dσ`. -/
theorem setIntegral_preimage_norm_of_homogeneous {I : Set ℝ} (hI : MeasurableSet I)
    (hI₀ : I ⊆ Ioi 0) {f : E → F} {k : ℝ}
    (hf : ∀ ω ∈ sphere (0 : E) 1, ∀ r ∈ I, f (r • ω) = r ^ k • f ω) :
    ∫ x in norm ⁻¹' I, f x ∂μ =
      (∫ r in I, r ^ (dim E - 1) * r ^ k) • ∫ ω, f ω ∂μ.toSphere :=
  setIntegral_preimage_norm_of_smul μ hI hI₀ hf

/-- `∫_{a < r ≤ b} r^{d-1} r^{-d} dr = log (b / a)` for `0 < a ≤ b` and `d ≥ 1`. -/
private theorem setIntegral_Ioc_pow_mul_rpow_neg {d : ℕ} (hd : d ≠ 0) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) : ∫ r in Ioc a b, r ^ (d - 1) * r ^ (-(d : ℝ)) = Real.log (b / a) := by
  rw [← intervalIntegral.integral_of_le hab, ← integral_inv_of_pos ha (ha.trans_le hab)]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le hab] at hr
  have hr₀ : 0 < r := ha.trans_le hr.1
  rw [rpow_neg hr₀.le, rpow_natCast, ← div_eq_mul_inv, div_eq_iff (pow_pos hr₀ _).ne',
    inv_mul_eq_div, eq_div_iff hr₀.ne', ← pow_succ,
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hd)]

/-- **The logarithmic shell integral of a homogeneous function of degree `-d`.**  If
`f (r • ω) = r ^ (-d) • f ω` for `a < r ≤ b`, `d = dim E`, then for `0 < a ≤ b`,
`∫_{a < ‖x‖ ≤ b} f dμ = log (b / a) • ∫_S f dσ`. -/
theorem setIntegral_preimage_norm_Ioc_of_homogeneous_neg_finrank {f : E → F} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hf : ∀ ω ∈ sphere (0 : E) 1, ∀ r ∈ Ioc a b, f (r • ω) = r ^ (-(dim E : ℝ)) • f ω) :
    ∫ x in norm ⁻¹' Ioc a b, f x ∂μ = Real.log (b / a) • ∫ ω, f ω ∂μ.toSphere := by
  rw [setIntegral_preimage_norm_of_homogeneous μ measurableSet_Ioc
    (fun r hr ↦ ha.trans hr.1) hf]
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [(Measure.toSphere_eq_zero_iff μ).2 hE]
  rw [setIntegral_Ioc_pow_mul_rpow_neg Module.finrank_pos.ne' ha hab]

/-- **The logarithmic integral of a homogeneous function of degree `-d` over an open shell**:
`∫_{a < ‖x‖ < b} f dμ = log (b / a) • ∫_S f dσ` for `0 < a ≤ b`.  This is the polar-coordinate
step at the end of the proof of `lem:infrared` of the Balaban supplement, for `f₂(·, ξ)` on the
annulus `2|ξ| < |ℓ| < π/2` in `d = 4`. -/
theorem setIntegral_preimage_norm_Ioo_of_homogeneous_neg_finrank {f : E → F} {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hf : ∀ ω ∈ sphere (0 : E) 1, ∀ r ∈ Ioo a b, f (r • ω) = r ^ (-(dim E : ℝ)) • f ω) :
    ∫ x in norm ⁻¹' Ioo a b, f x ∂μ = Real.log (b / a) • ∫ ω, f ω ∂μ.toSphere := by
  rw [setIntegral_preimage_norm_of_homogeneous μ measurableSet_Ioo
    (fun r hr ↦ ha.trans hr.1) hf]
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [(Measure.toSphere_eq_zero_iff μ).2 hE]
  rw [← integral_Ioc_eq_integral_Ioo,
    setIntegral_Ioc_pow_mul_rpow_neg Module.finrank_pos.ne' ha hab]

/-- **The logarithmic shell integral of a homogeneous function of degree `n` divided by
`‖x‖^{d+n}`**: if `g (r • ω) = r ^ n • g ω` for `a < r ≤ b`, then for `0 < a ≤ b`,
`∫_{a < ‖x‖ ≤ b} ‖x‖^{-(d+n)} g(x) dμ = log (b / a) • ∫_S g dσ`.  With `g` a product of `n` inner
products this gives the shell integrals of the spherical moments. -/
theorem setIntegral_preimage_norm_Ioc_inv_norm_pow_smul_of_homogeneous {g : E → F} {n : ℕ}
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hg : ∀ ω ∈ sphere (0 : E) 1, ∀ r ∈ Ioc a b, g (r • ω) = r ^ n • g ω) :
    ∫ x in norm ⁻¹' Ioc a b, (‖x‖ ^ (dim E + n))⁻¹ • g x ∂μ =
      Real.log (b / a) • ∫ ω, g ω ∂μ.toSphere := by
  rw [setIntegral_preimage_norm_Ioc_of_homogeneous_neg_finrank μ ha hab fun ω hω r hr ↦ ?_]
  · simp [mem_sphere_zero_iff_norm.1 (Subtype.prop _)]
  · have hr₀ : 0 < r := ha.trans hr.1
    rw [hg ω hω r hr, norm_smul, norm_of_nonneg hr₀.le, mem_sphere_zero_iff_norm.1 hω, mul_one,
      one_pow, inv_one, one_smul, smul_smul, pow_add, mul_inv, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hr₀.ne'), mul_one, rpow_neg hr₀.le, rpow_natCast]

/-- **Radial integrands on a set of radii**: on a nontrivial space, for a measurable `I`,
`∫_{‖x‖ ∈ I} f(‖x‖) dμ = σ(S) • ∫_{I ∩ (0, ∞)} r^{d-1} f(r) dr`, `σ(S) = d · μ(B(0, 1))`. -/
theorem setIntegral_preimage_norm_fun_norm' [Nontrivial E] {I : Set ℝ}
    (hI : MeasurableSet I) (f : ℝ → F) :
    ∫ x in norm ⁻¹' I, f ‖x‖ ∂μ =
      μ.toSphere.real univ • ∫ r in I ∩ Ioi 0, r ^ (dim E - 1) • f r := by
  have hind : (norm ⁻¹' I).indicator (fun x : E ↦ f ‖x‖) = fun x ↦ I.indicator f ‖x‖ :=
    funext fun x ↦ indicator_comp_right (g := f) (s := I) (fun x : E ↦ ‖x‖) (x := x)
  rw [← integral_indicator (measurable_norm hI), hind, integral_fun_norm_addHaar,
    toSphere_real_apply_univ, ← nsmul_eq_mul, smul_assoc,
    setIntegral_congr_fun measurableSet_Ioi (g := I.indicator fun r ↦ r ^ (dim E - 1) • f r)
      fun r _ ↦ ?_, setIntegral_indicator hI, inter_comm]
  by_cases hr : r ∈ I <;> simp [hr]

/-- **Radial integrands on a spherical shell**: for `I ⊆ (0, ∞)` measurable,
`∫_{‖x‖ ∈ I} f(‖x‖) dμ = σ(S) • ∫_I r^{d-1} f(r) dr`, `σ(S) = d · μ(B(0, 1))`. -/
theorem setIntegral_preimage_norm_fun_norm {I : Set ℝ} (hI : MeasurableSet I) (hI₀ : I ⊆ Ioi 0)
    (f : ℝ → F) :
    ∫ x in norm ⁻¹' I, f ‖x‖ ∂μ = μ.toSphere.real univ • ∫ r in I, r ^ (dim E - 1) • f r := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [preimage_norm_eq_empty hI₀, (Measure.toSphere_eq_zero_iff μ).2 hE]
  rw [setIntegral_preimage_norm_fun_norm' μ hI, inter_eq_left.2 hI₀]

/-- `r^{d-1} • r^p = r^{p + d - 1}` for `r > 0` and `d ≥ 1`. -/
private theorem pow_smul_rpow {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) (p : ℝ) :
    r ^ (d - 1) • r ^ p = r ^ (p + d - 1) := by
  rw [smul_eq_mul, add_sub_assoc, rpow_add hr, ← rpow_natCast, Nat.cast_sub hd, Nat.cast_one,
    mul_comm]

/-- **Powers of the norm on a shell**: for `p ≠ -d` and `0 < a ≤ b`,
`∫_{a < ‖x‖ ≤ b} ‖x‖^p dμ = σ(S) (b^{p+d} - a^{p+d}) / (p + d)`.  In `ℝ⁴` these are the annulus
integrals of `|ℓ|^{-3}` and `|ℓ|^{-6}` in the proof of `lem:infrared` of the Balaban
supplement. -/
theorem setIntegral_preimage_norm_Ioc_rpow {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hp : p ≠ -(dim E : ℝ)) :
    ∫ x in norm ⁻¹' Ioc a b, ‖x‖ ^ p ∂μ =
      μ.toSphere.real univ * ((b ^ (p + dim E) - a ^ (p + dim E)) / (p + dim E)) := by
  rw [setIntegral_preimage_norm_fun_norm μ measurableSet_Ioc (fun r hr ↦ ha.trans hr.1)
    (· ^ p), smul_eq_mul]
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [(Measure.toSphere_eq_zero_iff μ).2 hE]
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_congr (g := fun r ↦ r ^ (p + dim E - 1)) fun r hr ↦
      pow_smul_rpow Module.finrank_pos (ha.trans_le (uIcc_of_le hab ▸ hr).1) p,
    integral_rpow (.inr ⟨fun h ↦ hp (by linarith), by simp [uIcc_of_le hab, ha.not_ge]⟩),
    sub_add_cancel]

/-- **Powers of the norm on an open shell**: for `p ≠ -d` and `0 < a ≤ b`,
`∫_{a < ‖x‖ < b} ‖x‖^p dμ = σ(S) (b^{p+d} - a^{p+d}) / (p + d)`, as on the half-open shell
(`setIntegral_preimage_norm_Ioc_rpow`). -/
theorem setIntegral_preimage_norm_Ioo_rpow {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hp : p ≠ -(dim E : ℝ)) :
    ∫ x in norm ⁻¹' Ioo a b, ‖x‖ ^ p ∂μ =
      μ.toSphere.real univ * ((b ^ (p + dim E) - a ^ (p + dim E)) / (p + dim E)) := by
  rw [← setIntegral_preimage_norm_Ioc_rpow μ ha hab hp,
    setIntegral_preimage_norm_fun_norm μ measurableSet_Ioo (fun r hr ↦ ha.trans hr.1) (· ^ p),
    setIntegral_preimage_norm_fun_norm μ measurableSet_Ioc (fun r hr ↦ ha.trans hr.1) (· ^ p),
    integral_Ioc_eq_integral_Ioo]

/-- **The logarithmic shell integral**: `∫_{a < ‖x‖ ≤ b} ‖x‖^{-d} dμ = σ(S) log (b / a)` for
`0 < a ≤ b`; in `ℝ⁴`, `∫_{μ < |x| ≤ 1} |x|^{-4} dx = 2π² log μ⁻¹`. -/
theorem setIntegral_preimage_norm_Ioc_rpow_neg_finrank {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in norm ⁻¹' Ioc a b, ‖x‖ ^ (-(dim E : ℝ)) ∂μ =
      μ.toSphere.real univ * Real.log (b / a) := by
  rw [setIntegral_preimage_norm_Ioc_of_homogeneous_neg_finrank μ ha hab fun ω hω r hr ↦ ?_]
  · simp [mem_sphere_zero_iff_norm.1 (Subtype.prop _), mul_comm]
  · rw [norm_smul, norm_of_nonneg (ha.trans hr.1).le, mem_sphere_zero_iff_norm.1 hω, mul_one,
      one_rpow, smul_eq_mul, mul_one]

/-- **Powers of the norm on a ball**: for `p > -d` and `r ≥ 0`,
`∫_{‖x‖ < r} ‖x‖^p dμ = σ(S) r^{p+d} / (p + d)`.  In `ℝ⁴` this is the inner-ball integral
`∫_{|ℓ| < r} |ℓ|^{-2} d⁴ℓ = π² r²` of the proof of `lem:infrared` of the Balaban supplement. -/
theorem setIntegral_ball_norm_rpow {p r : ℝ} (hp : -(dim E : ℝ) < p) (hr : 0 ≤ r) :
    ∫ x in ball (0 : E) r, ‖x‖ ^ p ∂μ =
      μ.toSphere.real univ * (r ^ (p + dim E) / (p + dim E)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hp₀ : p ≠ 0 := by
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, neg_zero] at hp
      exact hp.ne'
    simp [Subsingleton.elim _ (0 : E), zero_rpow hp₀, (Measure.toSphere_eq_zero_iff μ).2 hE]
  have hball : ball (0 : E) r = norm ⁻¹' Iio r := by ext; simp
  rw [hball, setIntegral_preimage_norm_fun_norm' μ measurableSet_Iio (· ^ p),
    smul_eq_mul, inter_comm, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_congr_ae (g := fun r ↦ r ^ (p + dim E - 1)) ?_,
    integral_rpow (.inl (by linarith)), sub_add_cancel,
    zero_rpow (by linarith : p + (dim E : ℝ) ≠ 0), sub_zero]
  refine .of_forall fun s hs ↦ ?_
  rw [uIoc_of_le hr] at hs
  exact pow_smul_rpow Module.finrank_pos hs.1 p

/-- **Powers of the norm outside a ball**: for `p < -d` and `a > 0`,
`∫_{‖x‖ > a} ‖x‖^p dμ = -σ(S) a^{p+d} / (p + d)`.  In `ℝ⁴` these are the outer integrals of
`|ℓ|^{-5}` and `|ℓ|^{-6}` in the proof of `lem:infrared` of the Balaban supplement. -/
theorem setIntegral_preimage_norm_Ioi_rpow {a p : ℝ} (ha : 0 < a) (hp : p < -(dim E : ℝ)) :
    ∫ x in norm ⁻¹' Ioi a, ‖x‖ ^ p ∂μ =
      μ.toSphere.real univ * (-a ^ (p + dim E) / (p + dim E)) := by
  rw [setIntegral_preimage_norm_fun_norm μ measurableSet_Ioi (fun r hr ↦ ha.trans hr)
    (· ^ p), smul_eq_mul]
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [(Measure.toSphere_eq_zero_iff μ).2 hE]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun r ↦ r ^ (p + dim E - 1)) fun r hr ↦
      pow_smul_rpow Module.finrank_pos (ha.trans hr) p,
    integral_Ioi_rpow_of_lt (by linarith) ha, sub_add_cancel]

/-- **Integrability of the powers of the norm on a ball**: `x ↦ ‖x‖^p` is integrable on every
ball `‖x‖ < r` for `p > -d`. -/
theorem integrableOn_ball_norm_rpow {p : ℝ} (hp : -(dim E : ℝ) < p) (r : ℝ) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ p) (ball 0 r) μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact (integrableOn_const (C := ‖(0 : E)‖ ^ p) measure_ball_lt_top.ne).congr_fun
      (fun x _ ↦ by rw [Subsingleton.elim x 0]) measurableSet_ball
  rw [integrableOn_fun_norm_addHaar μ (f := (· ^ p))]
  rcases le_or_gt r 0 with hr | hr
  · simp [Ioo_eq_empty_of_le hr]
  have hint := intervalIntegral.intervalIntegrable_rpow' (r := p + dim E - 1) (by linarith)
    (a := 0) (b := r)
  refine (hint.1.mono_set Ioo_subset_Ioc_self).congr_fun
    (fun s hs ↦ (pow_smul_rpow Module.finrank_pos hs.1 p).symm) measurableSet_Ioo

/-- **Powers of the norm are integrable outside a ball** for `p < -d`: there
`‖x‖^p ≤ (1 + 1/r)^{-p} (1 + ‖x‖)^p` (`integrable_one_add_norm`). -/
theorem integrableOn_preimage_norm_Ioi_rpow {r p : ℝ} (hr : 0 < r) (hp : p < -(dim E : ℝ)) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ p) (norm ⁻¹' Ioi r) μ := by
  have hint := ((integrable_one_add_norm (μ := μ) (r := -p) (by linarith)).const_mul
    ((1 + 1 / r) ^ (-p))).integrableOn (s := norm ⁻¹' Ioi r)
  have hp₀ : p ≤ 0 := by
    have := (dim E).cast_nonneg (α := ℝ)
    linarith
  refine hint.mono' (measurable_norm.pow_const p).aestronglyMeasurable
    ((ae_restrict_iff' (measurableSet_Ioi.preimage measurable_norm)).2
      (.of_forall fun x hx ↦ ?_))
  have hx : r < ‖x‖ := hx
  have hx₀ : 0 < ‖x‖ := hr.trans hx
  rw [Real.norm_of_nonneg (by positivity), neg_neg]
  calc ‖x‖ ^ p = (1 + 1 / r) ^ (-p) * ((1 + 1 / r) * ‖x‖) ^ p := by
        rw [Real.mul_rpow (by positivity) hx₀.le, ← mul_assoc, ← Real.rpow_add (by positivity),
          neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ (1 + 1 / r) ^ (-p) * (1 + ‖x‖) ^ p := by
        gcongr ?_ * ?_
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ hp₀
        have : 1 ≤ 1 / r * ‖x‖ := by
          rw [one_div, inv_mul_eq_div, one_le_div hr]
          exact hx.le
        linarith

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The translate by `-a` of the closed ball of radius `r` around `a` is the closed ball around
`0`. -/
private theorem preimage_add_right_closedBall (a : E) (r : ℝ) :
    (· + a) ⁻¹' closedBall a r = closedBall (0 : E) r := by
  simp

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The closed ball of radius `r` around `a` lies in the closed ball of radius `r + ‖a‖`
around `0`. -/
private theorem closedBall_subset_closedBall_add_norm (a : E) (r : ℝ) :
    closedBall a r ⊆ closedBall (0 : E) (r + ‖a‖) :=
  closedBall_subset_closedBall' (by simp)

/-- **Translated powers of the norm are integrable on a closed ball** for `p > -d`: the closed
ball `‖x + a‖ ≤ r` lies in the ball of radius `r + ‖a‖ + 1` (`integrableOn_ball_norm_rpow`). -/
theorem integrableOn_closedBall_norm_add_rpow {p r : ℝ} (hp : -(dim E : ℝ) < p) (a : E) :
    IntegrableOn (fun x : E ↦ ‖x + a‖ ^ p) (closedBall 0 r) μ := by
  rw [← preimage_add_right_closedBall a r]
  exact ((measurePreserving_add_right μ a).integrableOn_comp_preimage
    (measurableEmbedding_addRight a) (f := fun y ↦ ‖y‖ ^ p)).2
    ((integrableOn_ball_norm_rpow μ hp (r + ‖a‖ + 1)).mono_set
      ((closedBall_subset_closedBall_add_norm a r).trans
        (closedBall_subset_ball (by linarith))))

/-- **Powers of the norm on a closed ball**: for `p > -d` and `r ≥ 0`,
`∫_{‖x‖ ≤ r} ‖x‖^p dμ = σ(S) r^{p+d} / (p + d)`. -/
theorem setIntegral_closedBall_norm_rpow [Nontrivial E] {p r : ℝ} (hp : -(dim E : ℝ) < p)
    (hr : 0 ≤ r) :
    ∫ x in closedBall (0 : E) r, ‖x‖ ^ p ∂μ =
      μ.toSphere.real univ * (r ^ (p + dim E) / (p + dim E)) := by
  rw [setIntegral_congr_set (Measure.addHaar_closedBall_ae_eq_ball μ 0 r),
    setIntegral_ball_norm_rpow μ hp hr]

/-- **Translated powers of the norm on a closed ball**: for `p > -d`, `r ≥ 0` and any `a`,
`∫_{‖x‖ ≤ r} ‖x + a‖^p dμ ≤ σ(S) (r + ‖a‖)^{p+d} / (p + d)`, the closed ball `‖x + a‖ ≤ r`
lying in the closed ball of radius `r + ‖a‖`.  In `ℝ⁴` this bounds the integrals of
`|ℓ ± ξ|^{-2}` over the inner ball `|ℓ| ≤ 2|ξ|` in the proof of `lem:infrared` of the Balaban
supplement. -/
theorem setIntegral_closedBall_norm_add_rpow_le [Nontrivial E] {p r : ℝ} (hp : -(dim E : ℝ) < p)
    (hr : 0 ≤ r) (a : E) :
    ∫ x in closedBall (0 : E) r, ‖x + a‖ ^ p ∂μ ≤
      μ.toSphere.real univ * ((r + ‖a‖) ^ (p + dim E) / (p + dim E)) := by
  have h := (measurePreserving_add_right μ a).setIntegral_preimage_emb
    (measurableEmbedding_addRight a) (fun y ↦ ‖y‖ ^ p) (closedBall a r)
  rw [preimage_add_right_closedBall] at h
  rw [h, ← setIntegral_closedBall_norm_rpow μ hp (by positivity)]
  exact setIntegral_mono_set ((integrableOn_ball_norm_rpow μ hp (r + ‖a‖ + 1)).mono_set
      (closedBall_subset_ball (by linarith))) (.of_forall fun y ↦ by positivity)
    (.of_forall fun _ hy ↦ closedBall_subset_closedBall_add_norm a r hy)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The cone `(0, 1) • A` over a subset `A` of the unit sphere is carried by a linear isometry
equivalence to the cone over the image of `A`. -/
private theorem Ioo_smul_image_preimage {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E ≃ₗᵢ[ℝ] G) (s : Set (sphere (0 : G) 1)) :
    Ioo (0 : ℝ) 1 • ((↑) '' ((fun ω : sphere (0 : E) 1 ↦ (⟨T ω, by simp⟩ : sphere (0 : G) 1)) ⁻¹'
      s) : Set E) = T ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
  ext x
  simp only [mem_smul, mem_image, mem_preimage, Subtype.exists, exists_and_right,
    exists_eq_right]
  constructor
  · rintro ⟨r, hr, ω, ⟨hω, hs⟩, rfl⟩
    exact ⟨r, hr, T ω, ⟨by simpa using hω, hs⟩, by simp⟩
  · rintro ⟨r, hr, ω, ⟨hω, hs⟩, hx⟩
    refine ⟨r, hr, T.symm ω, ⟨by simpa using hω, by simpa using hs⟩, ?_⟩
    rw [← T.symm_apply_apply x, ← hx, map_smul]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- **Invariance of the sphere measure**: a linear isometry equivalence `T : E ≃ₗᵢ[ℝ] G` carrying
`μ` to `ν` carries `μ.toSphere` to `ν.toSphere`. -/
theorem _root_.LinearIsometryEquiv.measurePreserving_toSphere {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G] (T : E ≃ₗᵢ[ℝ] G) {ν : Measure G}
    (hT : MeasurePreserving T μ ν) :
    MeasurePreserving (fun ω : sphere (0 : E) 1 ↦ (⟨T ω, by simp⟩ : sphere (0 : G) 1))
      μ.toSphere ν.toSphere := by
  have hmeas : Measurable fun ω : sphere (0 : E) 1 ↦ (⟨T ω, by simp⟩ : sphere (0 : G) 1) :=
    (T.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  have hT' : MeasurePreserving T.toHomeomorph.toMeasurableEquiv μ ν := hT
  rw [Measure.map_apply hmeas hs, toSphere_apply' _ (hmeas hs), toSphere_apply' _ hs,
    Ioo_smul_image_preimage, T.toLinearEquiv.finrank_eq]
  exact congrArg _ (hT'.measure_preimage_equiv _)

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- **Invariance of sphere integrals** under a linear isometry equivalence `T` preserving `μ`:
`∫_S g(T ω) dσ(ω) = ∫_S g dσ`.  See `MeasureTheory.integral_toSphere_comp_linearIsometryEquiv`
for an additive Haar measure, which every linear isometry preserves. -/
theorem integral_toSphere_comp_linearIsometryEquiv' (T : E ≃ₗᵢ[ℝ] E)
    (hT : MeasurePreserving T μ μ) (g : E → F) :
    ∫ ω, g (T ω) ∂μ.toSphere = ∫ ω, g ω ∂μ.toSphere :=
  (T.measurePreserving_toSphere μ hT).integral_comp
    (T.toHomeomorph.subtype fun _ ↦ by simp).measurableEmbedding (fun ω ↦ g ω)

/-- **Invariance of sphere integrals under the linear isometries**: for an additive Haar measure
`μ` and a linear isometry `T` of `E`, `∫_S g(T ω) dσ(ω) = ∫_S g dσ`. -/
theorem integral_toSphere_comp_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E) (g : E → F) :
    ∫ ω, g (T ω) ∂μ.toSphere = ∫ ω, g ω ∂μ.toSphere :=
  integral_toSphere_comp_linearIsometryEquiv' μ T (T.measurePreserving_addHaar μ) g

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- **The sphere measure is invariant under the antipodal map** `ω ↦ -ω`, if `μ` is invariant
under `x ↦ -x` (as every additive Haar measure is). -/
instance Measure.toSphere.instIsNegInvariant [μ.IsNegInvariant] : μ.toSphere.IsNegInvariant :=
  ⟨((LinearIsometryEquiv.neg ℝ).measurePreserving_toSphere μ (measurePreserving_neg μ)).map_eq⟩

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The sphere integral of `g (-ω)` is that of `g ω`, for `μ` invariant under `x ↦ -x`. -/
theorem integral_toSphere_comp_neg [μ.IsNegInvariant] (g : E → F) :
    ∫ ω, g (-(ω : E)) ∂μ.toSphere = ∫ ω, g ω ∂μ.toSphere :=
  (measurePreserving_neg μ.toSphere).integral_comp (MeasurableEquiv.neg _).measurableEmbedding
    fun ω ↦ g ω

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- **The sphere integral of an odd function is `0`**, for `μ` invariant under `x ↦ -x`. -/
theorem integral_toSphere_eq_zero_of_odd [μ.IsNegInvariant] {g : E → F} (hg : g.Odd) :
    ∫ ω, g ω ∂μ.toSphere = 0 := by
  have h := integral_toSphere_comp_neg μ g
  simp_rw [hg _, integral_neg] at h
  have h2 : (2 : ℝ) • ∫ ω, g ω ∂μ.toSphere = 0 := by
    rw [two_smul]
    nth_rw 1 [← h]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The shell `{x | a ≤ ‖x‖ ≤ b}` of a proper space is compact. -/
private theorem isCompact_preimage_norm_Icc {E : Type*} [SeminormedAddCommGroup E]
    [ProperSpace E] (a b : ℝ) : IsCompact (norm ⁻¹' Icc a b : Set E) :=
  (isCompact_closedBall (0 : E) b).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
    fun _ hx ↦ mem_closedBall_zero_iff.2 hx.2

omit [NormedSpace ℝ F] in
/-- A function continuous on the closed shell `{x | a ≤ ‖x‖ ≤ b}` is integrable on every shell
`{x | ‖x‖ ∈ I}` with `I ⊆ [a, b]`. -/
theorem integrableOn_preimage_norm_of_continuousOn_Icc {f : E → F} {a b : ℝ}
    (hf : ContinuousOn f (norm ⁻¹' Icc a b)) {I : Set ℝ} (hI : I ⊆ Icc a b) :
    IntegrableOn f (norm ⁻¹' I) μ :=
  (hf.integrableOn_compact (isCompact_preimage_norm_Icc a b)).mono_set (preimage_mono hI)

omit [NormedSpace ℝ F] in
/-- A function continuous away from the origin is integrable on every shell
`{x | ‖x‖ ∈ I}` with `I ⊆ [a, b]`, `a > 0`: for instance `x ↦ g x / ‖x‖ ^ n` for continuous `g`. -/
theorem integrableOn_preimage_norm_of_continuousOn {f : E → F} (hf : ContinuousOn f {0}ᶜ)
    {I : Set ℝ} {a b : ℝ} (ha : 0 < a) (hI : I ⊆ Icc a b) : IntegrableOn f (norm ⁻¹' I) μ :=
  integrableOn_preimage_norm_of_continuousOn_Icc μ (hf.mono fun _ hx h0 ↦ by
    rw [mem_singleton_iff.1 h0, mem_preimage, norm_zero] at hx
    exact ha.not_ge hx.1) hI

end MeasureTheory
