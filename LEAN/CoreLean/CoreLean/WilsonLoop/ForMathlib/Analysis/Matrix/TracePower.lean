module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# The trace of an even power of a Hermitian matrix and the operator norm

For a Hermitian matrix `A` with the eigenvalues `λ_i` and an even exponent `p`,
`Tr A^p = Σ_i λ_i^p = Σ_i |λ_i|^p`, and the operator norm of `A` (the `L²` operator norm) is
`max_i |λ_i|`.  Hence

`‖A‖^p ≤ Re Tr A^p ≤ (card n) ‖A‖^p`,  and  `‖A‖ ≤ (Re Tr A^p)^{1/p} ≤ (card n)^{1/p} ‖A‖`

for `p ≠ 0`: the Schatten `p`-norm of a Hermitian matrix is equivalent to its operator norm, with
the constant `(card n)^{1/p}`, which tends to `1` as `p → ∞`.  The function `A ↦ (Re Tr A^p)^{1/p}`
is `C^∞` where `Re Tr A^p > 0`, in particular at the nonzero Hermitian matrices.

## Main statements

* `Unitary.norm_conjStarAlgAut`: the conjugation by a unitary of a `C⋆`-ring preserves the norm.
* `Matrix.IsHermitian.trace_pow`: `Tr A^p = Σ_i λ_i^p`.
* `Matrix.IsHermitian.abs_eigenvalues_le_l2_opNorm`,
  `Matrix.IsHermitian.exists_abs_eigenvalues_eq_l2_opNorm`: `‖A‖ = max_i |λ_i|`.
* `Matrix.IsHermitian.l2_opNorm_pow_le_re_trace_pow`,
  `Matrix.IsHermitian.re_trace_pow_le_card_mul_l2_opNorm_pow`: `‖A‖^p ≤ Re Tr A^p ≤ n ‖A‖^p` for
  an even `p`.
* `Matrix.IsHermitian.l2_opNorm_le_re_trace_pow_rpow`,
  `Matrix.IsHermitian.re_trace_pow_rpow_le`: `‖A‖ ≤ (Re Tr A^p)^{1/p} ≤ n^{1/p} ‖A‖` for an even
  `p ≠ 0`.
* `Matrix.contDiffAt_re_trace_pow_rpow`: `A ↦ (Re Tr A^p)^{1/p}` is `C^∞` (over `ℝ`) at the complex
  matrices with `Re Tr A^p > 0`.

## Implementation notes

A Mathlib candidate, next to `Matrix.IsHermitian.trace_eq_sum_eigenvalues` in
`Mathlib/Analysis/Matrix/Spectrum.lean`.  The operator norm is `Matrix.Norms.L2Operator`, the norm
of the `C⋆`-algebra of matrices, so that the conjugation by the unitary of the spectral theorem
preserves it (`Unitary.norm_conjStarAlgAut`).  That the operator norm is the largest absolute
value of an eigenvalue is also the `C⋆`-algebraic `IsSelfAdjoint.spectralRadius_eq_nnNorm`; the
direct route through the spectral theorem gives the eigenvalues of
`Matrix.IsHermitian.eigenvalues` themselves.
-/

open Finset

open scoped Matrix.Norms.L2Operator

/-- **The conjugation by a unitary of a `C⋆`-ring preserves the norm**: `‖u x u⋆‖ = ‖x‖`. -/
theorem Unitary.norm_conjStarAlgAut {S R : Type*} [CommSemiring S] [StarRing S] [NormedRing R]
    [StarRing R] [CStarRing R] [Algebra S R] [StarModule S R] (u : unitary R) (x : R) :
    ‖Unitary.conjStarAlgAut S R u x‖ = ‖x‖ := by
  rw [Unitary.conjStarAlgAut_apply, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem u.2),
    CStarRing.norm_coe_unitary_mul]

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

namespace IsHermitian

variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)
include hA

/-- **The trace of a power of a Hermitian matrix** is the sum of the powers of its
eigenvalues; at `p = 1` this is `Matrix.IsHermitian.trace_eq_sum_eigenvalues`. -/
theorem trace_pow (p : ℕ) : (A ^ p).trace = ∑ i, ((hA.eigenvalues i ^ p : ℝ) : 𝕜) := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [← map_pow, diagonal_pow, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, one_mul, trace_diagonal]
  simp

/-- **The operator norm of a Hermitian matrix is the norm of its eigenvalues** (the supremum
norm of the vector of the eigenvalues). -/
theorem l2_opNorm_eq_norm_eigenvalues :
    ‖A‖ = ‖(RCLike.ofReal ∘ hA.eigenvalues : n → 𝕜)‖ := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.norm_conjStarAlgAut, l2_opNorm_diagonal]

/-- The eigenvalues of a Hermitian matrix are bounded by its operator norm. -/
theorem abs_eigenvalues_le_l2_opNorm (i : n) : |hA.eigenvalues i| ≤ ‖A‖ := by
  rw [hA.l2_opNorm_eq_norm_eigenvalues]
  simpa using norm_le_pi_norm (RCLike.ofReal ∘ hA.eigenvalues : n → 𝕜) i

/-- **The operator norm of a Hermitian matrix is the largest absolute value of its
eigenvalues** (compare `IsSelfAdjoint.spectralRadius_eq_nnNorm`). -/
theorem exists_abs_eigenvalues_eq_l2_opNorm [Nonempty n] : ∃ i, |hA.eigenvalues i| = ‖A‖ := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ |hA.eigenvalues i|
  refine ⟨i, (hA.abs_eigenvalues_le_l2_opNorm i).antisymm ?_⟩
  rw [hA.l2_opNorm_eq_norm_eigenvalues]
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun j ↦ by simpa using hi j

/-- For an even `p`, the real part of `Tr A^p` is the sum of the `p`-th powers of the absolute
values of the eigenvalues. -/
theorem re_trace_pow_of_even {p : ℕ} (hp : Even p) :
    RCLike.re (A ^ p).trace = ∑ i, |hA.eigenvalues i| ^ p := by
  rw [hA.trace_pow, map_sum]
  simp [hp.pow_abs]

/-- **`‖A‖^p ≤ Re Tr A^p`** for a Hermitian matrix and an even `p ≠ 0`. -/
theorem l2_opNorm_pow_le_re_trace_pow {p : ℕ} (hp : Even p) (hp0 : p ≠ 0) :
    ‖A‖ ^ p ≤ RCLike.re (A ^ p).trace := by
  rw [hA.re_trace_pow_of_even hp]
  cases isEmpty_or_nonempty n
  · have : A = 0 := Subsingleton.elim _ _
    simp [this, zero_pow hp0]
  · obtain ⟨i, hi⟩ := hA.exists_abs_eigenvalues_eq_l2_opNorm
    rw [← hi]
    exact Finset.single_le_sum (f := fun j ↦ |hA.eigenvalues j| ^ p)
      (fun j _ ↦ by positivity) (Finset.mem_univ i)

/-- **`Re Tr A^p ≤ (card n) ‖A‖^p`** for a Hermitian matrix and an even `p`. -/
theorem re_trace_pow_le_card_mul_l2_opNorm_pow {p : ℕ} (hp : Even p) :
    RCLike.re (A ^ p).trace ≤ Fintype.card n * ‖A‖ ^ p := by
  rw [hA.re_trace_pow_of_even hp, ← nsmul_eq_mul, ← Finset.card_univ]
  exact Finset.sum_le_card_nsmul _ _ _ fun i _ ↦
    pow_le_pow_left₀ (abs_nonneg _) (hA.abs_eigenvalues_le_l2_opNorm i) p

/-- **The operator norm is at most the Schatten `p`-norm** `(Re Tr A^p)^{1/p}` of a Hermitian
matrix, for an even `p ≠ 0`. -/
theorem l2_opNorm_le_re_trace_pow_rpow {p : ℕ} (hp : Even p) (hp0 : p ≠ 0) :
    ‖A‖ ≤ RCLike.re (A ^ p).trace ^ (1 / p : ℝ) := by
  have h := Real.rpow_le_rpow (by positivity) (hA.l2_opNorm_pow_le_re_trace_pow hp hp0)
    (by positivity : (0 : ℝ) ≤ 1 / p)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (by simpa),
    Real.rpow_one] at h

/-- **The Schatten `p`-norm `(Re Tr A^p)^{1/p}` of a Hermitian matrix is at most
`(card n)^{1/p}` times its operator norm**, for an even `p ≠ 0`. -/
theorem re_trace_pow_rpow_le {p : ℕ} (hp : Even p) (hp0 : p ≠ 0) :
    RCLike.re (A ^ p).trace ^ (1 / p : ℝ) ≤ (Fintype.card n : ℝ) ^ (1 / p : ℝ) * ‖A‖ := by
  have h0 : 0 ≤ RCLike.re (A ^ p).trace :=
    (pow_nonneg (norm_nonneg _) p).trans (hA.l2_opNorm_pow_le_re_trace_pow hp hp0)
  refine (Real.rpow_le_rpow h0 (hA.re_trace_pow_le_card_mul_l2_opNorm_pow hp)
    (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (by simpa), Real.rpow_one]

end IsHermitian

/-- **The Schatten `p`-norm is smooth where the trace is positive**: `A ↦ (Re Tr A^p)^{1/p}` is
`C^∞` over `ℝ` at the complex matrices `A` with `Re Tr A^p > 0`, for instance at the nonzero
Hermitian matrices for an even `p ≠ 0` (`IsHermitian.l2_opNorm_pow_le_re_trace_pow`).  It is
stated for complex matrices: the smoothness of `X ↦ X^p` is over the field of the matrices, and
Mathlib has no `NormedSpace ℝ (Matrix m m 𝕜)` for a general `RCLike 𝕜` to restrict it to. -/
theorem contDiffAt_re_trace_pow_rpow {m : Type*} [Fintype m] [DecidableEq m] (p : ℕ)
    {A : Matrix m m ℂ} (hA : 0 < (A ^ p).trace.re) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (fun X : Matrix m m ℂ ↦ (X ^ p).trace.re ^ (1 / p : ℝ)) A := by
  have hpow : ContDiff ℂ k fun X : Matrix m m ℂ ↦ X ^ p := contDiff_id.pow p
  have htr : ContDiff ℝ k fun X : Matrix m m ℂ ↦ (X ^ p).trace.re :=
    Complex.reCLM.contDiff.comp
      (((traceLinearMap m ℂ ℂ).toContinuousLinearMap.contDiff.comp hpow).restrict_scalars ℝ)
  exact (Real.contDiffAt_rpow_const_of_ne hA.ne').comp A htr.contDiffAt

end Matrix
