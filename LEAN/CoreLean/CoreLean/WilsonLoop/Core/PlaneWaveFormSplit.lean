module

public import CoreLean.WilsonLoop.Core.CurrentTermSplit
public import CoreLean.WilsonLoop.Core.PlaneWaveFormLinear
public import CoreLean.WilsonLoop.Core.PlaneWaveFormMulVec

/-!
# A bilinear form with a prescribed leg on the plane waves

## Main statements

* `planeWaveForm_bilinearComp_eq_sum` reads a finite sum of bilinear forms term by term.
* `planeWaveForm_bilinearComp_right` substitutes the matrix of a leg in the second
  slot. The map on fields need only be known on the two quadratures of the wave.
* `planeWaveForm_eq_polarisationSplitForm` gives the two mixed terms and the quadratic
  term for a Hermitian form along two linear maps.

## Implementation notes

The leg is only assumed to act on the real fields `φ ∘ (e^{ip·y} c)`, `φ : ℂ → E` real linear, which
include both quadratures of the wave.  No relation between the labels `q` and `-q` is used.

## References

Supplement `S-prop:current-terms` (c), `S-eq:current-polarisation-split`, `S-sec:symbols`.
-/

@[expose] public section

open Matrix

noncomputable section

namespace CoreLean.WilsonLoop

variable {K : ℕ} [NeZero K] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Fields" => (Fin 4 × Site K → E)

/-- The form at the plane waves of a finite sum of bilinear forms, read between two linear maps
of the fields (`S-sec:symbols`).  The sum need only be known on the ranges of the two maps. -/
theorem planeWaveForm_bilinearComp_eq_sum {ι : Type*} (s : Finset ι) {Φ : V →L[ℝ] V →L[ℝ] ℂ}
    {f : ι → V →L[ℝ] V →L[ℝ] ℂ} {A B : Fields →L[ℝ] V}
    (h : ∀ x y, Φ (A x) (B y) = ∑ i ∈ s, f i (A x) (B y)) (q : Site K) :
    planeWaveForm (Φ.bilinearComp A B) q =
      ∑ i ∈ s, planeWaveForm ((f i).bilinearComp A B) q := by
  have he : Φ.bilinearComp A B = ∑ i ∈ s, (f i).bilinearComp A B := by
    ext x y
    rw [_root_.sum_apply, _root_.sum_apply]
    exact h x y
  rw [he, planeWaveForm_sum]

/-- Pullback along two linear maps, in opposite order, gives the adjoint matrix for
a Hermitian form (`S-eq:current-polarisation-split`). -/
theorem conjTranspose_planeWaveForm_bilinearComp {Φ : V →L[ℝ] V →L[ℝ] ℂ}
    (hΦ : ∀ x y, star (Φ x y) = Φ y x) (A B : Fields →L[ℝ] V) (q : Site K) :
    (planeWaveForm (Φ.bilinearComp A B) q)ᴴ = planeWaveForm (Φ.bilinearComp B A) q := by
  have he : (Matrix.of (bilinearCoeff (Φ.bilinearComp A B)))ᴴ =
      Matrix.of (bilinearCoeff (Φ.bilinearComp B A)) := by
    ext i j
    simp only [conjTranspose_apply, Matrix.of_apply, bilinearCoeff, star_smul, star_trivial,
      star_sum, ContinuousLinearMap.bilinearComp_apply, hΦ]
  rw [planeWaveForm, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, he,
    planeWaveForm, Matrix.mul_assoc]

/-- Substitute the leg in the second argument of a bilinear form evaluated at plane
waves. The first argument is arbitrary (`S-eq:current-leg`). -/
theorem planeWaveForm_bilinearComp_right {q : Site K} {Δ : Matrix (Fin 4) (Fin 4) ℂ}
    {J D : Fields →L[ℝ] V}
    (hJ : ∀ c (φ : ℂ →ₗ[ℝ] E), J (φ ∘ planeWaveField q c) =
      D (φ ∘ planeWaveField q (Δ *ᵥ c)))
    (Φ : V →L[ℝ] V →L[ℝ] ℂ) (A : Fields →L[ℝ] V) :
    planeWaveForm (Φ.bilinearComp A J) q =
      planeWaveForm (Φ.bilinearComp A D) q * Δ := by
  refine Matrix.ext_iff_mulVec.2 fun v ↦ ?_
  rw [← mulVec_mulVec]
  refine planeWaveForm_mulVec_congr fun B X l ↦ ?_
  exact congrArg (Φ (A B)) (hJ v (l.smulRight X))

/-- **The finite split** (`S-prop:current-terms` (c), `S-eq:current-polarisation-split`).
The mixed derivative and the current-current derivative are the two entries of `Φ`
tested against `D`. The matrix of the leg acts by its adjoint on the first slot. -/
theorem planeWaveForm_eq_polarisationSplitForm {q : Site K} {Δ : Matrix (Fin 4) (Fin 4) ℂ}
    {J D : Fields →L[ℝ] V}
    (hJ : ∀ c (φ : ℂ →ₗ[ℝ] E), J (φ ∘ planeWaveField q c) =
      D (φ ∘ planeWaveField q (Δ *ᵥ c)))
    {Φ : V →L[ℝ] V →L[ℝ] ℂ} (hΦ : ∀ x y, star (Φ x y) = Φ y x)
    {A : Fields →L[ℝ] V} {F : Fields → ℝ}
    (hF : ∀ x y, (polarisation F x y : ℂ) =
      Φ (J x) (A y) + Φ (A x) (J y) + Φ (J x) (J y)) :
    planeWaveSymbol F q = ((K : ℂ) ^ 4)⁻¹ •
      polarisationSplitForm Δ (planeWaveForm (Φ.bilinearComp D A) q)
        (planeWaveForm (Φ.bilinearComp D A) q) (planeWaveForm (Φ.bilinearComp D D) q) := by
  have hl (B : Fields →L[ℝ] V) :
      planeWaveForm (Φ.bilinearComp J B) q =
        Δᴴ * planeWaveForm (Φ.bilinearComp D B) q := by
    rw [← conjTranspose_planeWaveForm_bilinearComp hΦ B J,
      planeWaveForm_bilinearComp_right hJ, conjTranspose_mul,
      conjTranspose_planeWaveForm_bilinearComp hΦ]
  have he : ContinuousLinearMap.compL ℝ _ ℝ ℂ Complex.ofRealCLM ∘L polarisation F =
      Φ.bilinearComp J A + Φ.bilinearComp A J + Φ.bilinearComp J J := by
    ext x y
    exact hF x y
  rw [planeWaveSymbol, polarisationMatrix_eq_matrixOf_bilinearCoeff, he]
  change _ • planeWaveForm _ q = _
  rw [planeWaveForm_add, planeWaveForm_add, hl, planeWaveForm_bilinearComp_right hJ,
    planeWaveForm_bilinearComp_right hJ, hl, polarisationSplitForm,
    conjTranspose_planeWaveForm_bilinearComp hΦ]

end CoreLean.WilsonLoop
