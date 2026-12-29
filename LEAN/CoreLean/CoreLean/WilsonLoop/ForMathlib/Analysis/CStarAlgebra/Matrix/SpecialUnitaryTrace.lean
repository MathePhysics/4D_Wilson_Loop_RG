module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Unitary.ArgBound
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import CoreLean.WilsonLoop.ForMathlib.Basic.Complex.BigOperators
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The trace of a special unitary matrix near `1` is quadratically close to its size

Let `U` be a unitary `n × n` matrix of determinant one, with `h = ‖U - 1‖` in the operator norm
(`Matrix.Norms.L2Operator`).  Its eigenvalues, the roots `e^{iω_j}` of its characteristic
polynomial counted with multiplicity, `ω_j ∈ (-π, π]`, have `|ω_j| ≤ (π/3) h` if `h ≤ 1`
(`Unitary.abs_arg_le_of_mem_spectrum`).  If moreover `n h < 6`, then `|Σ_j ω_j| < 2π`, while
`e^{iΣ_j ω_j} = det U = 1`, so that `Σ_j ω_j = 0`.  Hence
`Tr U - n = Σ_j (e^{iω_j} - 1 - iω_j)`, and `|e^{iω} - 1 - iω| ≤ ω²/2` gives

`|Tr U - n| ≤ (π²/18) n h²`.

This is the matrix content of [WL] `lem:near-one` (`eq:near-one-sum` and the bound after it),
where `n h ≤ 2` and the angles are bounded by `1.05 h`; here `π/3 < 1.05` and the condition
`n h < 6` is weaker.

## Main statements

* `Matrix.norm_eq_one_of_mem_roots_charpoly`, `Matrix.exp_I_mul_arg_of_mem_roots_charpoly`: the
  eigenvalues of a unitary matrix are `e^{iω}` with `ω = arg z`.
* `Matrix.abs_arg_le_of_mem_roots_charpoly`: `|ω_j| ≤ (π/3) ‖U - 1‖` for a unitary `U` with
  `‖U - 1‖ ≤ 1`.
* `Matrix.sum_arg_roots_charpoly_eq_zero`: `Σ_j ω_j = 0` for `U ∈ SU(n)`, `‖U - 1‖ ≤ 1` and
  `n ‖U - 1‖ < 6`.
* `Matrix.trace_sub_card_eq_sum`: `Tr U - n = Σ_j (e^{iω_j} - 1 - iω_j)` if `Σ_j ω_j = 0`
  ([WL] `eq:near-one-sum`).
* `Matrix.norm_trace_sub_card_le`: `‖Tr U - n‖ ≤ (π²/18) n ‖U - 1‖²` for `U ∈ SU(n)`,
  `‖U - 1‖ ≤ 1` and `n ‖U - 1‖ < 6`.

## Implementation notes

The eigenvalues are the multiset `U.charpoly.roots`, whose product is `det U`
(`Matrix.det_eq_prod_roots_charpoly`), whose sum is `Tr U` (`Matrix.trace_eq_sum_roots_charpoly`)
and whose number is `n` (`Matrix.card_roots_charpoly`); each lies in the spectrum
(`Matrix.mem_spectrum_iff_isRoot_charpoly`), on which the C⋆-algebra bounds of `Unitary` act.
No diagonalisation is needed.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `lem:near-one` and its proof, `eq:near-one-sum`.
-/

@[expose] public section

open Complex Real Polynomial

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The eigenvalues of a unitary matrix have modulus one. -/
theorem norm_eq_one_of_mem_roots_charpoly {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) {z : ℂ}
    (hz : z ∈ U.charpoly.roots) : ‖z‖ = 1 :=
  spectrum.norm_eq_one_of_unitary hU (mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hz))

/-- An eigenvalue `z` of a unitary matrix is `e^{iω}` with its angle `ω = arg z`. -/
theorem exp_I_mul_arg_of_mem_roots_charpoly {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    {z : ℂ} (hz : z ∈ U.charpoly.roots) : cexp (I * arg z) = z := by
  simpa [norm_eq_one_of_mem_roots_charpoly hU hz, mul_comm I] using norm_mul_exp_arg_mul_I z

/-- **The eigenvalue angles of a unitary matrix near `1`** ([WL], proof of `lem:near-one`): if
`‖U - 1‖ ≤ 1`, every eigenvalue `e^{iω}` of `U`, `ω ∈ (-π, π]`, has `|ω| ≤ (π/3) ‖U - 1‖`. -/
theorem abs_arg_le_of_mem_roots_charpoly {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (h : ‖U - 1‖ ≤ 1) {z : ℂ} (hz : z ∈ U.charpoly.roots) : |arg z| ≤ π / 3 * ‖U - 1‖ :=
  Unitary.abs_arg_le_of_mem_spectrum hU h
    (mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots hz))

/-- **The eigenvalue angles of a special unitary matrix near `1` add up to zero** ([WL], proof of
`lem:near-one`): if `det U = 1`, `‖U - 1‖ ≤ 1` and `n ‖U - 1‖ < 6`, then `Σ_j ω_j = 0`, since
`e^{iΣ_j ω_j} = det U = 1` and `|Σ_j ω_j| ≤ (π/3) n ‖U - 1‖ < 2π`. -/
theorem sum_arg_roots_charpoly_eq_zero {U : Matrix n n ℂ} (hU : U ∈ specialUnitaryGroup n ℂ)
    (h : ‖U - 1‖ ≤ 1) (hn : Fintype.card n * ‖U - 1‖ < 6) :
    (U.charpoly.roots.map arg).sum = 0 := by
  rw [mem_specialUnitaryGroup_iff] at hU
  set S := (U.charpoly.roots.map arg).sum
  have hexp : cexp (I * S) = 1 := by
    rw [Complex.ofReal_multiset_sum, Multiset.map_map, Function.comp_def,
      ← Multiset.sum_map_mul_left, Complex.exp_multiset_sum, Multiset.map_map, Function.comp_def,
      Multiset.map_congr rfl fun z hz ↦ exp_I_mul_arg_of_mem_roots_charpoly hU.1 hz,
      Multiset.map_id', ← det_eq_prod_roots_charpoly, hU.2]
  have hS : |S| < 2 * π := by
    calc |S| ≤ (U.charpoly.roots.map fun z ↦ |arg z|).sum := by
          simpa [Multiset.map_map] using
            Multiset.abs_sum_le_sum_abs (s := U.charpoly.roots.map arg)
      _ ≤ Fintype.card n * (π / 3 * ‖U - 1‖) :=
          (sum_map_roots_charpoly_le U fun z hz ↦
            abs_arg_le_of_mem_roots_charpoly hU.1 h hz).trans_eq (nsmul_eq_mul _ _)
      _ < 2 * π := by nlinarith [pi_pos]
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 hexp
  have hk' : S = k * (2 * π) := by simpa using congrArg Complex.im hk
  have h1 : |(k : ℝ)| < 1 := by
    rw [hk', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hS
    nlinarith [pi_pos]
  have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hk', hk0, Int.cast_zero, zero_mul]

/-- **[WL] `eq:near-one-sum`**: if the eigenvalue angles `ω_j` of a unitary matrix `U` add up to
zero, then `Tr U - n = Σ_j (e^{iω_j} - 1 - iω_j)`. -/
theorem trace_sub_card_eq_sum {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (hsum : (U.charpoly.roots.map arg).sum = 0) :
    U.trace - Fintype.card n =
      (U.charpoly.roots.map fun z ↦ cexp (I * arg z) - 1 - I * arg z).sum := by
  have hsum' : (U.charpoly.roots.map fun z ↦ (arg z : ℂ)).sum = 0 := by
    rw [← Function.comp_def, ← Multiset.map_map, ← Complex.ofReal_multiset_sum, hsum,
      ofReal_zero]
  rw [Multiset.map_congr rfl fun z hz ↦ by rw [exp_I_mul_arg_of_mem_roots_charpoly hU hz],
    Multiset.sum_map_sub, Multiset.sum_map_sub, Multiset.sum_map_mul_left, hsum', mul_zero,
    sub_zero, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, card_roots_charpoly,
    nsmul_one, trace_eq_sum_roots_charpoly]

/-- **The trace of a special unitary matrix near `1`** ([WL] `lem:near-one`): if `det U = 1`,
`‖U - 1‖ ≤ 1` and `n ‖U - 1‖ < 6`, then `‖Tr U - n‖ ≤ (π²/18) n ‖U - 1‖²`. -/
theorem norm_trace_sub_card_le {U : Matrix n n ℂ} (hU : U ∈ specialUnitaryGroup n ℂ)
    (h : ‖U - 1‖ ≤ 1) (hn : Fintype.card n * ‖U - 1‖ < 6) :
    ‖U.trace - Fintype.card n‖ ≤ π ^ 2 / 18 * Fintype.card n * ‖U - 1‖ ^ 2 := by
  have hsum := sum_arg_roots_charpoly_eq_zero hU h hn
  rw [mem_specialUnitaryGroup_iff] at hU
  rw [trace_sub_card_eq_sum hU.1 hsum]
  calc _ ≤ (U.charpoly.roots.map fun z ↦ ‖cexp (I * arg z) - 1 - I * arg z‖).sum := by
        simpa [Multiset.map_map] using norm_multiset_sum_le
          (U.charpoly.roots.map fun z ↦ cexp (I * arg z) - 1 - I * arg z)
    _ ≤ Fintype.card n * ((π / 3 * ‖U - 1‖) ^ 2 / 2) :=
        (sum_map_roots_charpoly_le U fun z hz ↦
          (Real.norm_exp_I_mul_ofReal_sub_one_sub_le (arg z)).trans <| by
            rw [← sq_abs (arg z)]
            gcongr
            exact abs_arg_le_of_mem_roots_charpoly hU.1 h hz).trans_eq (nsmul_eq_mul _ _)
    _ = π ^ 2 / 18 * Fintype.card n * ‖U - 1‖ ^ 2 := by ring

end Matrix
