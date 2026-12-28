module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The exponential of a multiple of a Hermitian matrix, in its eigenbasis

For a Hermitian matrix `X = U D U*` (`Matrix.IsHermitian.spectral_theorem`) and `z ∈ ℂ`, the
exponential `e^{zX} = U e^{zD} U*` is diagonal in the same eigenbasis, so that
`Tr e^{zX} = Σ_k e^{z λ_k}` over the eigenvalues `λ_k` of `X`
(`Matrix.IsHermitian.trace_exp_smul`).  The eigenvalues are bounded by the operator norm,
`|λ_k| ≤ ‖X‖` (`Matrix.IsHermitian.abs_eigenvalues_le`).

## Main statements

* `Matrix.IsHermitian.exp_smul_eq`: `e^{zX} = U diag(e^{z λ_k}) U*`.
* `Matrix.IsHermitian.trace_exp_smul`: `Tr e^{zX} = Σ_k e^{z λ_k}`.
* `Matrix.IsHermitian.abs_eigenvalues_le`: `|λ_k| ≤ ‖X‖` in the operator norm.

## Implementation notes

Mathlib candidates, for `Mathlib/Analysis/Matrix/Spectrum.lean` (next to
`Matrix.IsHermitian.trace_eq_sum_eigenvalues`).
-/

@[expose] public section

open NormedSpace

namespace Matrix.IsHermitian

variable {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} (hX : X.IsHermitian)

include hX

/-- The spectral theorem, `X = U D U*` with `U = hX.eigenvectorUnitary` and the real diagonal
`D` of the eigenvalues, as a product of matrices. -/
theorem eq_mul_diagonal_mul_star :
    X = (hX.eigenvectorUnitary : Matrix n n ℂ) * diagonal (fun k ↦ (hX.eigenvalues k : ℂ)) *
      star (hX.eigenvectorUnitary : Matrix n n ℂ) := by
  have := hX.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  exact this

/-- **The exponential of a multiple of a Hermitian matrix in its eigenbasis**:
`e^{zX} = U diag(e^{z λ_k}) U*`, with `U = hX.eigenvectorUnitary`. -/
theorem exp_smul_eq (z : ℂ) :
    NormedSpace.exp (z • X) = (hX.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun k ↦ Complex.exp (z * hX.eigenvalues k)) *
        star (hX.eigenvectorUnitary : Matrix n n ℂ) := by
  set U : Matrix n n ℂ := (hX.eigenvectorUnitary : Matrix n n ℂ)
  have hU : U ∈ unitaryGroup n ℂ := hX.eigenvectorUnitary.2
  have h₁ : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).1 hU
  have h₂ : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').1 hU
  set W : (Matrix n n ℂ)ˣ := ⟨U, star U, h₁, h₂⟩
  have e : z • X = (W : Matrix n n ℂ) * diagonal (fun k ↦ z * hX.eigenvalues k) *
      ((W⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    refine (congrArg (z • ·) hX.eq_mul_diagonal_mul_star).trans ?_
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    rfl
  rw [e, Matrix.exp_units_conj, Matrix.exp_diagonal]
  congr 2
  funext k
  simp only [Pi.exp_def]
  rw [← Complex.exp_eq_exp_ℂ]

/-- **The trace of the exponential of a multiple of a Hermitian matrix**:
`Tr e^{zX} = Σ_k e^{z λ_k}`. -/
theorem trace_exp_smul (z : ℂ) :
    (NormedSpace.exp (z • X)).trace = ∑ k, Complex.exp (z * hX.eigenvalues k) := by
  have h₂ : star (hX.eigenvectorUnitary : Matrix n n ℂ) * hX.eigenvectorUnitary = 1 :=
    (Matrix.mem_unitaryGroup_iff').1 hX.eigenvectorUnitary.2
  rw [hX.exp_smul_eq, Matrix.trace_mul_cycle, h₂, Matrix.one_mul, trace_diagonal]

open scoped Matrix.Norms.L2Operator in
/-- **The eigenvalues of a Hermitian matrix are bounded by its operator norm**. -/
theorem abs_eigenvalues_le (k : n) : |hX.eigenvalues k| ≤ ‖X‖ := by
  have hU := hX.eigenvectorUnitary.2
  have hnorm : ‖X‖ = ‖(diagonal fun k ↦ (hX.eigenvalues k : ℂ) : Matrix n n ℂ)‖ := by
    rw [congrArg norm hX.eq_mul_diagonal_mul_star, CStarRing.norm_mul_mem_unitary _
      (Unitary.star_mem hU), CStarRing.norm_mem_unitary_mul _ hU]
  rw [hnorm, l2_opNorm_diagonal]
  simpa using norm_le_pi_norm (fun k ↦ (hX.eigenvalues k : ℂ)) k

end Matrix.IsHermitian
