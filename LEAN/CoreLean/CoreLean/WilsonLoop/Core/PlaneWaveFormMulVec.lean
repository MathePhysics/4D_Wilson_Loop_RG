module

public import CoreLean.WilsonLoop.Core.BlochFibreIntegrandFibres

/-!
# Evaluating a bilinear form on plane waves

## Main statements

* `planeWaveForm_mulVec_congr` compares the action of two matrix symbols on vectors
  by testing the second argument of the forms on the real and imaginary parts of waves.
* `planeWaveForm_mulVec_d1sym` reads the Ward identity in the second argument alone.
  It applies to a mixed derivative without any assumption of symmetry.

## Implementation notes

The plane wave of `q` and that of `-q` may coincide, so a wave is tested through the real fields
`b ↦ l(w(b)) X` for the real-linear functionals `l` of `ℂ`, not through the two labels.

## References

Core `def:polarisation` (ii), Supplement `S-sec:symbols`, `S-prop:current-terms` (c), (e).
-/

@[expose] public section

open Matrix Finset Module CoreLean.MomentumSymbols

noncomputable section

namespace CoreLean.WilsonLoop

variable {K : ℕ} [NeZero K] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

local notation "Fields" => (Fin 4 × Site K → E)

/-- **The columns on a general wave** (`S-sec:symbols`).
The coefficient matrix acts by applying the complex extension to the second argument
and averaging over the Lie algebra directions. -/
theorem bilinearCoeff_mulVec_apply (Φ : Fields →L[ℝ] Fields →L[ℝ] ℂ)
    (w : Fin 4 × Site K → ℂ) (b : Fin 4 × Site K) :
    (Matrix.of (bilinearCoeff Φ) *ᵥ w) b =
      (finrank ℝ E : ℂ)⁻¹ * ∑ i,
        (Φ (Pi.single b (stdOrthonormalBasis ℝ E i))).toLinearMap.extendSingle
          (stdOrthonormalBasis ℝ E i) w := by
  simp only [mulVec, dotProduct, of_apply, bilinearCoeff, LinearMap.extendSingle_apply,
    ContinuousLinearMap.coe_coe, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Compare the actions on two waves by the real fields in each direction. The two
labels `q` and `-q` may coincide (`S-sec:symbols`). -/
theorem planeWaveForm_mulVec_congr {Φ Ψ : Fields →L[ℝ] Fields →L[ℝ] ℂ}
    {q : Site K} {v w : Fin 4 → ℂ}
    (h : ∀ (B : Fields) (X : E) (l : ℂ →ₗ[ℝ] ℝ),
      Φ B (fun b ↦ l (planeWaveField q v b) • X) =
        Ψ B (fun b ↦ l (planeWaveField q w b) • X)) :
    planeWaveForm Φ q *ᵥ v = planeWaveForm Ψ q *ᵥ w := by
  simp only [planeWaveForm, ← mulVec_mulVec, planeWaveMatrix_mulVec]
  apply congrArg (mulVec _)
  funext b
  rw [bilinearCoeff_mulVec_apply, bilinearCoeff_mulVec_apply]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.extendSingle_re_im, LinearMap.extendSingle_re_im]
  exact congrArg₂ (· + ·) (h _ _ Complex.reLm)
    (congrArg (Complex.I • ·) (h _ _ Complex.imLm))

/-- **Annihilation of the gradient in the second slot** (`S-prop:current-terms` (e)).
Only gradients of invariant real site functions are needed. -/
theorem planeWaveForm_mulVec_d1sym {Φ : Fields →L[ℝ] Fields →L[ℝ] ℂ} (q : Site K)
    (h : ∀ (l : Site K → ℝ), (∀ t ∈ (planeWave q).ker, ∀ x, l (x + t) = l x) →
      ∀ (X : E) (B : Fields), Φ B (bondGradient E fun x ↦ l x • X) = 0) :
    planeWaveForm Φ q *ᵥ d1sym (momentum q) = 0 := by
  refine Eq.trans (planeWaveForm_mulVec_congr (Ψ := Φ) (w := 0) ?_) (mulVec_zero _)
  intro B X l
  have he : (fun b ↦ l (planeWaveField q (d1sym (momentum q)) b) • X) =
      bondGradient E (fun x ↦ l (planeWave q x) • X) := by
    funext b
    rw [← bondGradient_planeWave, bondGradient_apply, map_sub, sub_smul, bondGradient_apply]
  rw [he, h _ (fun t ht x ↦ by rw [AddChar.map_add_eq_mul, AddChar.mem_ker.1 ht, mul_one])]
  simp [planeWaveField, ← Pi.zero_def]

end CoreLean.WilsonLoop
