module

public import CoreLean.WilsonLoop.Core.BlochFibreIntegrandFibres

/-!
# The form at the plane waves is linear in the bilinear form

## Main statements

* `planeWaveForm_zero`, `planeWaveForm_add`, `planeWaveForm_smul`, `planeWaveForm_sum`: the matrix
  `W_q^* [Φ] W_q` of a bilinear form `Φ` at the plane waves of `q` (`planeWaveForm`) is linear
  in `Φ`.

## Implementation notes

These belong with `planeWaveForm`; they are stated here because that module has about two hundred
and fifty modules downstream, which an addition there would rebuild.

## References

Supplement `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Matrix

noncomputable section

namespace CoreLean.WilsonLoop

variable {K : ℕ} [NeZero K] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

local notation "Fields" => (Fin 4 × Site K → E)

/-- Evaluation at plane waves is additive (`S-sec:symbols`). -/
@[simp]
theorem planeWaveForm_add (Φ Ψ : Fields →L[ℝ] Fields →L[ℝ] ℂ) (q : Site K) :
    planeWaveForm (Φ + Ψ) q = planeWaveForm Φ q + planeWaveForm Ψ q := by
  simp only [planeWaveForm, bilinearCoeff_add, ← Matrix.add_mul, ← Matrix.mul_add]
  rfl

/-- Evaluation at the plane waves is homogeneous (`S-sec:symbols`). -/
@[simp]
theorem planeWaveForm_smul (c : ℝ) (Φ : Fields →L[ℝ] Fields →L[ℝ] ℂ) (q : Site K) :
    planeWaveForm (c • Φ) q = c • planeWaveForm Φ q := by
  rw [planeWaveForm, planeWaveForm, bilinearCoeff_smul]
  exact (congrArg (· * planeWaveMatrix q)
    (Matrix.mul_smul _ c (Matrix.of (bilinearCoeff Φ)))).trans (Matrix.smul_mul c _ _)

/-- The form `0` has the matrix `0`. -/
@[simp]
theorem planeWaveForm_zero (q : Site K) :
    planeWaveForm (0 : Fields →L[ℝ] Fields →L[ℝ] ℂ) q = 0 := by
  simpa using planeWaveForm_smul 0 (0 : Fields →L[ℝ] Fields →L[ℝ] ℂ) q

/-- Evaluation at the plane waves commutes with finite sums (`S-sec:symbols`). -/
@[simp]
theorem planeWaveForm_sum {ι : Type*} (s : Finset ι) (Φ : ι → Fields →L[ℝ] Fields →L[ℝ] ℂ)
    (q : Site K) : planeWaveForm (∑ i ∈ s, Φ i) q = ∑ i ∈ s, planeWaveForm (Φ i) q := by
  simp only [planeWaveForm, bilinearCoeff_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
  congr 2

end CoreLean.WilsonLoop
