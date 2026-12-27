module

public import CoreLean.AverageHolo

/-!
# Two moves of a configuration are one move

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) moves a configuration `U` by a matrix valued
`1`-form `X` to `e^{iX}U` (`AverageHolo.moveC`).  By Core `lem:product`,
`e^{iX}e^{iY} = e^{iΨ(X,Y)}` with `Ψ(X, Y) = (1/i) log(e^{iX}e^{iY})` (`CoreLean.psi`) for small
matrices, and `Ψ(X, Y)` is `X + Y` up to a constant times `‖X‖ ‖Y‖`; hence two small moves are one
move, by the form `Ψ` of the two at every bond.

## Main statements

* `CoreLean.LatticeKappa.expU_mul_expU_of_add_le`: `e^{iX}e^{iY} = e^{iΨ(X,Y)}` and
  `‖Ψ(X, Y)‖ ≤ (5/4)(‖X‖ + ‖Y‖)`, for matrices with `‖X‖ + ‖Y‖ ≤ 1/256`.
* `CoreLean.AverageHolo.moveC_moveC_eq_moveC_psi`: the same for the moves by two forms.

## Implementation notes

The factor `5/4` allows two applications, for the product of three exponentials: with
`‖X‖ + ‖Y‖ + ‖Z‖ ≤ 1/1024` they give `e^{iX}e^{iY}e^{iZ} = e^{iW}`,
`‖W‖ ≤ 2 (‖X‖ + ‖Y‖ + ‖Z‖)`, which is upstream's `RelativeAverage.three_exp`.

## References

* Core, `lem:product`, `eq:product`, `eq:product-lipschitz`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The product of two exponentials of small matrices**, a corollary of Core `lem:product`
(`eq:product-lipschitz` at `(0, 0)`): for `‖X‖ + ‖Y‖ ≤ 1/256`, `e^{iX}e^{iY} = e^{iΨ(X,Y)}` with
`‖Ψ(X, Y)‖ ≤ (5/4)(‖X‖ + ‖Y‖)`.  The range is narrower than that of the lemma (norms below `1/4`,
and at most `1/8` for the estimate), and the matrices are arbitrary, where the lemma has them in
`𝔤^c`. -/
theorem LatticeKappa.expU_mul_expU_of_add_le {X Y : Mat} (h : ‖X‖ + ‖Y‖ ≤ 1 / 256) :
    expU (Complex.I • X) * expU (Complex.I • Y) = expU (Complex.I • psi X Y) ∧
      ‖psi X Y‖ ≤ 5 / 4 * (‖X‖ + ‖Y‖) := by
  have hX := norm_nonneg X
  have hY := norm_nonneg Y
  refine ⟨expU_mul_expU (by linarith [Real.log_two_gt_d9]),
    (norm_psi_le' (by linarith) (by linarith)).trans ?_⟩
  nlinarith [sq_nonneg (‖X‖ - ‖Y‖), mul_nonneg (add_nonneg hX hY) (sub_nonneg.2 h)]

/-- **Two small moves are one move** (Core, `lem:product` at every bond): for forms with
`‖X‖ + ‖X'‖ ≤ 1/256` at every bond, `e^{iX}(e^{iX'}U) = e^{iZ}U` with `Z = Ψ(X, X')`, which at every
bond is at most `(5/4)(‖X‖ + ‖X'‖)`.  The values of `U`, `X` and `X'` are arbitrary. -/
theorem AverageHolo.moveC_moveC_eq_moveC_psi {n : ℕ} (U : Config N n) {X' X : Form1 N n}
    (h : ∀ μ x, ‖X μ x‖ + ‖X' μ x‖ ≤ 1 / 256) :
    moveC (moveC U X') X = moveC U (fun μ x ↦ psi (X μ x) (X' μ x)) ∧
      ∀ μ x, ‖psi (X μ x) (X' μ x)‖ ≤ 5 / 4 * (‖X μ x‖ + ‖X' μ x‖) :=
  ⟨funext₂ fun μ x ↦ by
      simp only [moveC, ← (LatticeKappa.expU_mul_expU_of_add_le (h μ x)).1, mul_assoc],
    fun μ x ↦ (LatticeKappa.expU_mul_expU_of_add_le (h μ x)).2⟩

end CoreLean
