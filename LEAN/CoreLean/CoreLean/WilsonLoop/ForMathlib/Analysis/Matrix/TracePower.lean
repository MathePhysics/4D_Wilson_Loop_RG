module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.FDeriv.Pow
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix.HilbertSchmidt
public import CoreLean.WilsonLoop.ForMathlib.Analysis.MeanInequalities

/-!
# The trace of an even power of a Hermitian matrix and the operator norm

For a Hermitian matrix `A` with the eigenvalues `λ_i` and an even exponent `p`,
`Tr A^p = Σ_i λ_i^p = Σ_i |λ_i|^p`, and the operator norm of `A` (the `L²` operator norm) is
`max_i |λ_i|`.  Hence

`‖A‖^p ≤ Re Tr A^p ≤ (card n) ‖A‖^p`,  and  `‖A‖ ≤ (Re Tr A^p)^{1/p} ≤ (card n)^{1/p} ‖A‖`

for `p ≠ 0`: the Schatten `p`-norm of a Hermitian matrix is equivalent to its operator norm, with
the constant `(card n)^{1/p}`, which tends to `1` as `p → ∞`.  The function `A ↦ (Re Tr A^p)^{1/p}`
is `C^∞` where `Re Tr A^p > 0`, in particular at the nonzero Hermitian matrices, and at a nonzero
Hermitian matrix its derivative has operator norm at most `(card n)^{1/p}`, the constant of the
equivalence.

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
* `Matrix.IsHermitian.norm_trace_pow_mul_le`: `‖Tr(A^k B)‖ ≤ (Σ_i |λ_i|^k) ‖B‖`.
* `Matrix.hasFDerivAt_trace_pow`, `Matrix.hasFDerivAt_re_trace_pow_rpow`: the derivatives of
  `X ↦ Tr X^p` and of `ρ(X) = (Re Tr X^p)^{1/p}`.
* `Matrix.IsHermitian.abs_fderiv_re_trace_pow_rpow_apply_le`,
  `Matrix.IsHermitian.norm_fderiv_re_trace_pow_rpow_le`: `‖Dρ(A)‖ ≤ (card n)^{1/p}` at a nonzero
  Hermitian `A`, for an even `p ≠ 0`, from `norm_trace_pow_mul_le` and Hölder's inequality
  (`Real.sum_rpow_sub_one_le`).  No Minkowski inequality for the Schatten norms is needed.

## Implementation notes

A Mathlib candidate, next to `Matrix.IsHermitian.trace_eq_sum_eigenvalues` in
`Mathlib/Analysis/Matrix/Spectrum.lean`.  The operator norm is `Matrix.Norms.L2Operator`, the norm
of the `C⋆`-algebra of matrices, so that the conjugation by the unitary of the spectral theorem
preserves it (`Unitary.norm_conjStarAlgAut`).  That the operator norm is the largest absolute
value of an eigenvalue is also the `C⋆`-algebraic `IsSelfAdjoint.spectralRadius_eq_nnNorm`; the
direct route through the spectral theorem gives the eigenvalues of
`Matrix.IsHermitian.eigenvalues` themselves.
-/

@[expose] public section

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

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **The trace of `diag(v) M`** is at most `(Σ_i ‖v_i‖) ‖M‖`. -/
theorem norm_trace_diagonal_mul_le (v : n → 𝕜) (M : Matrix n n 𝕜) :
    ‖(diagonal v * M).trace‖ ≤ (∑ i, ‖v i‖) * ‖M‖ := by
  rw [trace, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [diag_apply, diagonal_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (M.norm_apply_le_l2_opNorm i i) (norm_nonneg _)

namespace IsHermitian

variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)
include hA

/-- **The trace of `A^k B` for a Hermitian `A`** is at most `(Σ_i |λ_i|^k) ‖B‖`, with `λ_i` the
eigenvalues of `A` (a Hölder inequality between the trace norm and the operator norm). -/
theorem norm_trace_pow_mul_le (k : ℕ) (B : Matrix n n 𝕜) :
    ‖(A ^ k * B).trace‖ ≤ (∑ i, |hA.eigenvalues i| ^ k) * ‖B‖ := by
  set U := hA.eigenvectorUnitary
  have hAk : A ^ k = (U : Matrix n n 𝕜) *
      diagonal (fun i ↦ ((hA.eigenvalues i ^ k : ℝ) : 𝕜)) * star (U : Matrix n n 𝕜) := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [← map_pow, diagonal_pow, Unitary.conjStarAlgAut_apply]
    simp [Function.comp_def, Pi.pow_def, U, RCLike.algebraMap_eq_ofReal]
  have hB : ‖star (U : Matrix n n 𝕜) * B * U‖ = ‖B‖ := by
    simpa using Unitary.norm_conjStarAlgAut (S := 𝕜) (star U) B
  rw [hAk, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc]
  refine (norm_trace_diagonal_mul_le _ _).trans_eq ?_
  rw [hB]
  simp

/-- **`Re Tr A^p > 0`** for a nonzero Hermitian matrix and an even `p ≠ 0`. -/
theorem re_trace_pow_pos {p : ℕ} (hp : Even p) (hp0 : p ≠ 0) (hA0 : A ≠ 0) :
    0 < RCLike.re (A ^ p).trace :=
  (pow_pos (norm_pos_iff.2 hA0) p).trans_le (hA.l2_opNorm_pow_le_re_trace_pow hp hp0)

end IsHermitian

/-- **The derivative of `X ↦ Tr X^p`** is `Y ↦ p Tr(A^{p-1} Y)` (the trace is cyclic). -/
theorem hasFDerivAt_trace_pow (p : ℕ) (A : Matrix n n 𝕜) :
    HasFDerivAt (fun X : Matrix n n 𝕜 ↦ (X ^ p).trace)
      ((p : 𝕜) • (traceLinearMap n 𝕜 𝕜).toContinuousLinearMap.comp
        (ContinuousLinearMap.mul 𝕜 (Matrix n n 𝕜) (A ^ (p - 1)))) A := by
  refine ((traceLinearMap n 𝕜 𝕜).toContinuousLinearMap.hasFDerivAt.comp A
    (hasFDerivAt_pow' p)).congr_fderiv ?_
  ext Y : 1
  have h : ∀ i ∈ range p, (A ^ (p - 1 - i) * Y * A ^ i).trace = (A ^ (p - 1) * Y).trace :=
    fun i hi ↦ by
      rw [trace_mul_comm, ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le (by have := mem_range.1 hi; omega)]
  simp [sum_congr rfl h]

/-- **The derivative of the Schatten `p`-norm `ρ(X) = (Re Tr X^p)^{1/p}`** where `Re Tr A^p > 0`:
`Dρ(A) Y = (Re Tr A^p)^{1/p - 1} Re Tr(A^{p-1} Y)`, for `p ≠ 0`. -/
theorem hasFDerivAt_re_trace_pow_rpow {p : ℕ} (hp0 : p ≠ 0) {A : Matrix n n ℂ}
    (hA : 0 < (A ^ p).trace.re) :
    HasFDerivAt (fun X : Matrix n n ℂ ↦ (X ^ p).trace.re ^ (1 / p : ℝ))
      ((A ^ p).trace.re ^ (1 / p - 1 : ℝ) • (Complex.reCLM.comp
        (((traceLinearMap n ℂ ℂ).toContinuousLinearMap.comp
          (ContinuousLinearMap.mul ℂ (Matrix n n ℂ) (A ^ (p - 1)))).restrictScalars ℝ))) A := by
  have h := (Complex.reCLM.hasFDerivAt.comp A
    ((hasFDerivAt_trace_pow p A).restrictScalars ℝ)).rpow_const (p := 1 / p) (Or.inl hA.ne')
  refine h.congr_fderiv ?_
  ext Y : 1
  have : (p : ℝ) ≠ 0 := by exact_mod_cast hp0
  simp only [one_div, Function.comp_apply, Complex.reCLM_apply,
    ContinuousLinearMap.restrictScalars_smul, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.mul_apply',
    LinearMap.coe_toContinuousLinearMap', traceLinearMap_apply, smul_eq_mul, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  field_simp

namespace IsHermitian

/-- **The derivative of the Schatten `p`-norm at a nonzero Hermitian matrix is at most
`(card n)^{1/p}`** in operator norm, for an even `p ≠ 0`:
`|Dρ(A) Y| ≤ (card n)^{1/p} ‖Y‖`.  With the eigenvalues `λ_i` of `A`,
`|Re Tr(A^{p-1} Y)| ≤ (Σ |λ_i|^{p-1}) ‖Y‖ ≤ (card n)^{1/p} (Σ |λ_i|^p)^{(p-1)/p} ‖Y‖`
(`norm_trace_pow_mul_le`, `Real.sum_rpow_sub_one_le`). -/
theorem abs_fderiv_re_trace_pow_rpow_apply_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {p : ℕ}
    (hp : Even p) (hp0 : p ≠ 0) (hA0 : A ≠ 0) (Y : Matrix n n ℂ) :
    |fderiv ℝ (fun X : Matrix n n ℂ ↦ (X ^ p).trace.re ^ (1 / p : ℝ)) A Y| ≤
      (Fintype.card n : ℝ) ^ (1 / p : ℝ) * ‖Y‖ := by
  have hpos : 0 < (A ^ p).trace.re := hA.re_trace_pow_pos hp hp0 hA0
  rw [(hasFDerivAt_re_trace_pow_rpow hp0 hpos).fderiv]
  set S := (A ^ p).trace.re with hS
  have hS' : S = ∑ i, |hA.eigenvalues i| ^ (p : ℝ) := by
    rw [hS, ← RCLike.re_to_complex, hA.re_trace_pow_of_even hp]
    simp [Real.rpow_natCast]
  have hp1 : (1 : ℝ) < p := by
    obtain ⟨r, rfl⟩ := hp
    exact_mod_cast (by omega : 1 < r + r)
  have hsum : ∑ i, |hA.eigenvalues i| ^ (p - 1) ≤
      (Fintype.card n : ℝ) ^ (1 / p : ℝ) * S ^ (((p : ℝ) - 1) / p) := by
    have := Real.sum_rpow_sub_one_le univ (x := fun i ↦ |hA.eigenvalues i|)
      (fun _ _ ↦ abs_nonneg _) hp1
    rw [card_univ, ← hS'] at this
    refine le_of_eq_of_le (sum_congr rfl fun i _ ↦ ?_) this
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega), Nat.cast_one]
  have htr := hA.norm_trace_pow_mul_le (p - 1) Y
  have hp0' : (p : ℝ) ≠ 0 := by exact_mod_cast hp0
  have hSS : S ^ (1 / p - 1 : ℝ) * S ^ (((p : ℝ) - 1) / p) = 1 := by
    rw [← Real.rpow_add hpos, show (1 / p - 1 : ℝ) + ((p : ℝ) - 1) / p = 0 by field_simp; ring,
      Real.rpow_zero]
  change |S ^ (1 / p - 1 : ℝ) * (A ^ (p - 1) * Y).trace.re| ≤ _
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
  calc S ^ (1 / p - 1 : ℝ) * |(A ^ (p - 1) * Y).trace.re|
      ≤ S ^ (1 / p - 1 : ℝ) *
          ((Fintype.card n : ℝ) ^ (1 / p : ℝ) * S ^ (((p : ℝ) - 1) / p) * ‖Y‖) := by
        gcongr
        exact (Complex.abs_re_le_norm _).trans (htr.trans (by gcongr))
    _ = (Fintype.card n : ℝ) ^ (1 / p : ℝ) * ‖Y‖ * (S ^ (1 / p - 1 : ℝ) *
          S ^ (((p : ℝ) - 1) / p)) := by ring
    _ = (Fintype.card n : ℝ) ^ (1 / p : ℝ) * ‖Y‖ := by rw [hSS, mul_one]

/-- **The derivative of the Schatten `p`-norm at a nonzero Hermitian matrix has operator norm at
most `(card n)^{1/p}`**, for an even `p ≠ 0` (`abs_fderiv_re_trace_pow_rpow_apply_le`). -/
theorem norm_fderiv_re_trace_pow_rpow_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {p : ℕ}
    (hp : Even p) (hp0 : p ≠ 0) (hA0 : A ≠ 0) :
    ‖fderiv ℝ (fun X : Matrix n n ℂ ↦ (X ^ p).trace.re ^ (1 / p : ℝ)) A‖ ≤
      (Fintype.card n : ℝ) ^ (1 / p : ℝ) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Y ↦ by
    simpa only [Real.norm_eq_abs] using hA.abs_fderiv_re_trace_pow_rpow_apply_le hp hp0 hA0 Y

end IsHermitian

end Matrix
