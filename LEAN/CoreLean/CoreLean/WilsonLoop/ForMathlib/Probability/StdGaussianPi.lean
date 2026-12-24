module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.PiDependsOn

@[expose] public section

/-!
# The standard Gaussian measure of a product of Euclidean spaces

On the `L²` product `PiLp 2 E` of finite-dimensional real inner product spaces `E i`, the standard
Gaussian measure is the product of the standard Gaussian measures of the factors: its coordinates
are independent standard Gaussian vectors.  Hence the integral of a bilinear combination of two
functions of disjoint sets of coordinates is the bilinear combination of their integrals.

## Main statements

* `ProbabilityTheory.map_pi_stdGaussian`: `(Π i, stdGaussian (E i)).map toLp = stdGaussian`;
  `ProbabilityTheory.measurePreserving_ofLp_stdGaussian`: the coordinates `ofLp` carry the
  standard Gaussian measure to the product measure.
* `ProbabilityTheory.integral_stdGaussian_bilin_of_dependsOn`: **for functions `f`, `g` of
  disjoint sets of coordinates, `∫ J(f, g) dμ₀ = J(∫ f dμ₀, ∫ g dμ₀)`** for the standard Gaussian
  measure `μ₀`; `integrable_stdGaussian_bilin_of_dependsOn`: `J(f, g)` is integrable.

## Implementation notes

The functions are functions of the coordinates `x : Π i, E i`, composed with `WithLp.ofLp`, as
the conditioned integral of the Core (`CoreLean.WilsonLoop.ConditioningOperators.condIntegral`)
takes them.  `map_pi_stdGaussian` is a Mathlib candidate, next to
`ProbabilityTheory.map_pi_eq_stdGaussian` (the case `E i = ℝ`).

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of
  `lem:fluctuation-identity`(iii): "the component of `v(s; X)` on `S₀(Z₀ⁱ)` depends on `X` only at
  disjoint sets of bonds, the standard Gaussian measure being the product over the bonds".
-/

open MeasureTheory WithLp Function

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)]
  [∀ i, BorelSpace (E i)]

/-- **The standard Gaussian measure of an `L²` product is the product of the standard Gaussian
measures** of the factors: the coordinates of a standard Gaussian vector of `PiLp 2 E` are
independent standard Gaussian vectors of the `E i`. -/
theorem map_pi_stdGaussian :
    (Measure.pi fun i ↦ stdGaussian (E i)).map (toLp 2) = stdGaussian (PiLp 2 E) := by
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_pi, charFun_stdGaussian, ← Complex.ofReal_pow, PiLp.norm_sq_eq_of_L2,
    Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_div, Complex.exp_sum]
  simp_rw [charFun_stdGaussian, Complex.ofReal_pow]

/-- The coordinates `ofLp` carry the standard Gaussian measure of `PiLp 2 E` to the product of the
standard Gaussian measures. -/
theorem measurePreserving_ofLp_stdGaussian :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Π i, E i)).symm (stdGaussian (PiLp 2 E))
      (Measure.pi fun i ↦ stdGaussian (E i)) :=
  (MeasurePreserving.mk (MeasurableEquiv.toLp 2 (Π i, E i)).measurable
    map_pi_stdGaussian).symm

variable {G₁ G₂ G : Type*} [NormedAddCommGroup G₁] [NormedAddCommGroup G₂] [NormedAddCommGroup G]
  {S T : Set ι} {f : (Π i, E i) → G₁} {g : (Π i, E i) → G₂}

/-- **A bilinear combination of integrable functions of disjoint sets of coordinates is
integrable** for the standard Gaussian measure of `PiLp 2 E`. -/
theorem integrable_stdGaussian_bilin_of_dependsOn {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 G₁] [NormedSpace 𝕜 G₂] [NormedSpace 𝕜 G] (J : G₁ →L[𝕜] G₂ →L[𝕜] G)
    (hST : Disjoint S T) (hf : Integrable (fun x ↦ f (ofLp x)) (stdGaussian (PiLp 2 E)))
    (hg : Integrable (fun x ↦ g (ofLp x)) (stdGaussian (PiLp 2 E))) (hfS : DependsOn f S)
    (hgT : DependsOn g T) :
    Integrable (fun x ↦ J (f (ofLp x)) (g (ofLp x))) (stdGaussian (PiLp 2 E)) := by
  have he := measurePreserving_ofLp_stdGaussian (E := E)
  have hm := (MeasurableEquiv.toLp 2 (Π i, E i)).symm.measurableEmbedding
  exact (he.integrable_comp_emb (g := fun y ↦ J (f y) (g y)) hm).2 <|
    integrable_pi_bilin_of_dependsOn J hST ((he.integrable_comp_emb (g := f) hm).1 hf)
      ((he.integrable_comp_emb (g := g) hm).1 hg) hfS hgT

/-- **The integral of a bilinear combination of functions of disjoint sets of coordinates against
the standard Gaussian measure is the bilinear combination of the integrals** (the Core's proof of
`lem:fluctuation-identity`(iii), "the standard Gaussian measure being the product over the
bonds"): for integrable `f`, `g` which read only the disjoint sets of coordinates `S` and `T`,
`∫ J(f(X), g(X)) dμ₀(X) = J(∫ f dμ₀, ∫ g dμ₀)`. -/
theorem integral_stdGaussian_bilin_of_dependsOn {𝕜 : Type*} [RCLike 𝕜] [NormedSpace ℝ G₁]
    [NormedSpace 𝕜 G₁] [CompleteSpace G₁] [NormedSpace ℝ G₂] [NormedSpace 𝕜 G₂] [CompleteSpace G₂]
    [NormedSpace ℝ G] [NormedSpace 𝕜 G] [CompleteSpace G] (J : G₁ →L[𝕜] G₂ →L[𝕜] G)
    (hST : Disjoint S T) (hf : Integrable (fun x ↦ f (ofLp x)) (stdGaussian (PiLp 2 E)))
    (hg : Integrable (fun x ↦ g (ofLp x)) (stdGaussian (PiLp 2 E))) (hfS : DependsOn f S)
    (hgT : DependsOn g T) :
    ∫ x, J (f (ofLp x)) (g (ofLp x)) ∂stdGaussian (PiLp 2 E) =
      J (∫ x, f (ofLp x) ∂stdGaussian (PiLp 2 E)) (∫ x, g (ofLp x) ∂stdGaussian (PiLp 2 E)) := by
  have he := measurePreserving_ofLp_stdGaussian (E := E)
  have hm := (MeasurableEquiv.toLp 2 (Π i, E i)).symm.measurableEmbedding
  simp_rw [← MeasurableEquiv.toLp_symm_apply]
  rw [he.integral_comp' (fun y ↦ J (f y) (g y)), he.integral_comp' f, he.integral_comp' g]
  exact integral_pi_bilin_of_dependsOn J hST ((he.integrable_comp_emb (g := f) hm).1 hf)
    ((he.integrable_comp_emb (g := g) hm).1 hg) hfS hgT

end ProbabilityTheory
