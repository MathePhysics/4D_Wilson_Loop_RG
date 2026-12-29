module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.ProductPi

/-!
# The volume of `PiLp 2 E` is the product of the volumes of the factors

For a finite family `E i` of finite-dimensional real inner product spaces, the volume of the
inner product space `PiLp 2 E` (the Lebesgue measure of its scalar product
`⟪x, y⟫ = Σ i ⟪x i, y i⟫`) is the product `Measure.pi` of the volumes of the `E i`: the
identification `WithLp.ofLp : PiLp 2 E → Π i, E i` preserves the measures.  Mathlib has this for
`E i = ℝ` (`PiLp.volume_preserving_ofLp`) and for two factors
(`WithLp.volume_preserving_ofLp`).

The functions on a finite set of bonds with values in the Lie algebra carry the product of the
Lebesgue measures of the Lie algebra (`GaugeGroup.LieSpace`); this identifies them, as a measure
space, with the inner product space of their `ℓ²` scalar product, on which the Gaussian integrals
are computed by determinants (`LinearMap.IsPositive.integral_exp_neg_inner_div_two`).

## Main statements

* `PiLp.volume_preserving_ofLp_pi`, `PiLp.volume_preserving_toLp_pi`.
* `PiLp.integral_eq_integral_ofLp`: an integral over `Π i, E i` as an integral over `PiLp 2 E`.

## Implementation notes

The proof goes through the orthonormal basis `Pi.orthonormalBasis` of `PiLp 2 E` built from
orthonormal bases of the factors: in these coordinates both sides are the Lebesgue measure of
`Σ i, Fin (dim E i) → ℝ` (`measurePreserving_piCurry`).

A Mathlib candidate, for `Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean`.
-/

@[expose] public section

open MeasureTheory Module WithLp

namespace PiLp

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)]
  [∀ i, BorelSpace (E i)]

/-- **The volume of `PiLp 2 E` is the product of the volumes of the `E i`**: `WithLp.ofLp`
preserves the measures. -/
theorem volume_preserving_ofLp_pi :
    MeasurePreserving (@ofLp 2 (∀ i, E i)) volume volume := by
  let b : ∀ i, OrthonormalBasis (Fin (finrank ℝ (E i))) ℝ (E i) := fun i ↦ stdOrthonormalBasis ℝ _
  -- `PiLp 2 E → EuclideanSpace ℝ (Σ i, _) → (Σ i, _) → ℝ → Π i, (_ → ℝ) → Π i, E i`
  have h₁ := (Pi.orthonormalBasis b).measurePreserving_repr
  have h₂ := PiLp.volume_preserving_ofLp ((i : ι) × Fin (finrank ℝ (E i)))
  have h₃ := measurePreserving_piCurry (κ := fun i ↦ Fin (finrank ℝ (E i)))
    (X := fun _ _ ↦ ℝ) fun _ _ ↦ volume
  have h₄ := volume_preserving_pi fun i ↦
    (b i).measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin (finrank ℝ (E i))))
  convert! h₄.comp (h₃.comp (h₂.comp h₁)) using 1
  funext x i
  refine ((b i).repr.symm_apply_apply (x.ofLp i)).symm.trans (congrArg _ ?_)
  ext k
  exact (Pi.orthonormalBasis_repr b x.ofLp ⟨i, k⟩).symm

/-- **The volume of `PiLp 2 E` is the product of the volumes of the `E i`**: `WithLp.toLp`
preserves the measures. -/
theorem volume_preserving_toLp_pi :
    MeasurePreserving (@toLp 2 (∀ i, E i)) volume volume :=
  volume_preserving_ofLp_pi.symm (MeasurableEquiv.toLp 2 (∀ i, E i)).symm

/-- An integral against the product of the volumes is the integral over `PiLp 2 E`, without a
Jacobian factor. -/
theorem integral_eq_integral_ofLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (∀ i, E i) → F) : (∫ x, f x) = ∫ x : PiLp 2 E, f x.ofLp :=
  volume_preserving_toLp_pi.integral_comp
    (MeasurableEquiv.toLp 2 (∀ i, E i)).measurableEmbedding (fun x ↦ f x.ofLp)

end PiLp
