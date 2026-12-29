module

public import CoreLean.HessianExpansion

/-!
# The normalised trace in the operator norm

For the operator norm of matrices (`Matrix.Norms.L2Operator`), the normalised trace
`tr = N⁻¹ Tr` of the Core (`def:group`(ii); upstream's `CoreLean.ntr`), as a continuous linear
functional (upstream's `CoreLean.ntrL`), has norm at most one (`CoreLean.norm_ntrL_le_one`, from
upstream's `CoreLean.norm_ntr_le_opNorm`), and exactly one for `N ≠ 0`, where `tr 1 = 1`
(`CoreLean.ntr_one`).  This is one of the two facts of the proof of [WL] `lem:word-norm` on the
factors of a word: the traces are normalised (the other, that the transports have norm one, is
`CoreLean.WilsonLoop.Irrep.norm_toHom`).

## Main statements

* `CoreLean.ntr_one`: `tr 1 = 1` for `N ≠ 0`.
* `CoreLean.norm_ntrL_le_one`, `CoreLean.norm_ntrL`: `‖tr‖ ≤ 1`, and `‖tr‖ = 1` for `N ≠ 0`.

## References

* The Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:group`(ii) (the normalised
  trace); [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `def:loop-ensemble`(iii) (the normalised
  characters) and `lem:word-norm`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

variable {N : ℕ}

/-- **The normalised trace of the identity is one** (Core `def:group`(ii)): `N⁻¹ Tr 1 = 1` for
`N ≠ 0`. -/
@[simp]
theorem ntr_one [NeZero N] : ntr (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  rw [ntr, Matrix.trace_one, Fintype.card_fin,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne N))]

/-- **The normalised trace has norm at most one** for the operator norm of matrices
(Core `def:group`(ii) for the trace):
`|N⁻¹ Tr X| ≤ ‖X‖` (`norm_ntr_le_opNorm`); for `N = 0` the normalised trace is `0`. -/
theorem norm_ntrL_le_one : ‖(ntrL : Matrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ by
    rw [ntrL_apply, one_mul]
    rcases N.eq_zero_or_pos with rfl | hN
    · simp [ntr]
    · have : NeZero N := ⟨hN.ne'⟩
      exact norm_ntr_le_opNorm X

/-- **The normalised trace has norm one** for the operator norm of matrices, `N ≠ 0`. -/
theorem norm_ntrL [NeZero N] : ‖(ntrL : Matrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ)‖ = 1 :=
  norm_ntrL_le_one.antisymm <| by
    simpa [ntrL_apply, ntr_one] using (ntrL : Matrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ).le_opNorm 1

end CoreLean
