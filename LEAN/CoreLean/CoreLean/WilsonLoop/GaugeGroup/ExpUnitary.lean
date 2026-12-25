module

public import CoreLean.CentralBond
public import CoreLean.CloseTransports
public import CoreLean.MovedTransportsII
public import CoreLean.WilsonLoop.GaugeGroup
public import Mathlib.Analysis.CStarAlgebra.Exponential

/-!
# The exponentials `e^{iX}` of self-adjoint matrices

Bounds of `e^{iX}` for self-adjoint matrices `X`, in the form of the units `CoreLean.expU (i X)` in
which the transports and the averages are written.  Upstream has the exponential of matrices
(`CoreLean.expU`), the function `Ψ` of `lem:product` (`CoreLean.psi`) and the Lipschitz bound in a
C⋆-algebra (`CoreLean.CentralBond.norm_exp_sub_exp_le`).

## Main statements

* `CoreLean.isU_expU_I_smul`: `e^{iX}` is unitary.
* `CoreLean.norm_expU_sub_expU_le`: `‖e^{iX} - e^{iY}‖ ≤ ‖X - Y‖`.
* `CoreLean.norm_expU_I_smul_sub_one_le`: `‖e^{iZ} - 1‖ ≤ ‖Z‖`.
* `CoreLean.mul_norm_le_norm_expU_sub_expU`: `q ‖A‖ ≤ (π/2) ‖e^{i(1-q)A} - e^{iA}‖`.
* `CoreLean.isSelfAdjoint_psi`: `Ψ(X, Y)` is self-adjoint.
* `CoreLean.norm_expU_sub_expU_mul_expU_le`: `‖e^{iZ} - e^{iX} e^{iY}‖ ≤ ‖Z - X - Y‖ + 256 ‖X‖ ‖Y‖`
  for small `X`, `Y`.
* `CoreLean.expU_I_smul_logM`: `e^{i (1/i) log W} = W`.

## References

* Core (`BALABAN_CORE.tex`), `lem:logarithm`, `lem:product`.
-/

@[expose] public section

open Matrix NormedSpace

open scoped Matrix.Norms.L2Operator

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths

/-- `e^{iX}` is unitary for a self-adjoint `X`. -/
theorem isU_expU_I_smul {X : Mat} (hX : IsSelfAdjoint X) : IsU (expU (Complex.I • X)) := by
  have h := (selfAdjoint.expUnitary (⟨X, hX⟩ : selfAdjoint Mat)).2
  rwa [selfAdjoint.expUnitary_coe] at h

/-- `‖e^{iX} - e^{iY}‖ ≤ ‖X - Y‖` for self-adjoint matrices `X`, `Y`. -/
theorem norm_expU_sub_expU_le {X Y : Mat} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y) :
    ‖(expU (Complex.I • X) : Mat) - expU (Complex.I • Y)‖ ≤ ‖X - Y‖ := by
  rcases subsingleton_or_nontrivial Mat with h | h
  · rw [Subsingleton.elim ((expU (Complex.I • X) : Mat) - expU (Complex.I • Y)) 0, norm_zero]
    exact norm_nonneg _
  · exact CentralBond.norm_exp_sub_exp_le X Y hX hY

/-- `‖e^{iZ} - 1‖ ≤ ‖Z‖` for a self-adjoint matrix `Z`. -/
theorem norm_expU_I_smul_sub_one_le {Z : Mat} (hZ : IsSelfAdjoint Z) :
    ‖((expU (Complex.I • Z) : GLN) : Mat) - 1‖ ≤ ‖Z‖ := by
  simpa using norm_expU_sub_expU_le hZ (IsSelfAdjoint.zero Mat)

/-- `(2/π) q ‖A‖ ≤ ‖e^{i(1-q)A} - e^{iA}‖` for a self-adjoint `A` with `‖A‖ ≤ π` and `q ∈ [0, 1]`:
the right side is `‖e^{iqA} - 1‖` (`lem:logarithm`(iii) of the Core). -/
theorem mul_norm_le_norm_expU_sub_expU {A : Mat} (hA : IsSelfAdjoint A) (hA₁ : ‖A‖ ≤ Real.pi)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    q * ‖A‖ ≤ Real.pi / 2 *
      ‖(expU (Complex.I • ((1 - q) • A)) : Mat) - expU (Complex.I • A)‖ := by
  have hq : ‖q • A‖ = q * ‖A‖ := by rw [norm_smul, Real.norm_of_nonneg hq₀]
  have hsa : ∀ t : ℝ, IsSelfAdjoint (t • A) := fun t ↦ (IsSelfAdjoint.all t).smul hA
  have hc : Commute (Complex.I • ((1 - q) • A)) (Complex.I • (q • A)) :=
    (((Commute.refl A).smul_right q).smul_left (1 - q)).smul_right Complex.I |>.smul_left Complex.I
  have hs : Complex.I • A = Complex.I • ((1 - q) • A) + Complex.I • (q • A) := by
    rw [← smul_add, ← add_smul, sub_add_cancel, one_smul]
  have h := (ChartBounds.chart_iii (X := q • A) (hsa q)
    (by rw [hq]; nlinarith [norm_nonneg A])).2.1
  have e : ‖(expU (Complex.I • ((1 - q) • A)) : Mat) - expU (Complex.I • A)‖ =
      ‖exp (Complex.I • (q • A)) - 1‖ := by
    rw [hs, expU_add_of_commute hc, Units.val_mul, ← mul_one_sub,
      CStarRing.norm_mem_unitary_mul _ (isU_expU_I_smul (hsa (1 - q))), norm_sub_rev, expU_val]
  rw [e, ← hq]
  exact h

/-! ### Products -/

/-- `Ψ(X, Y)` is self-adjoint for self-adjoint matrices `X`, `Y` with `‖X‖, ‖Y‖ ≤ 1/64`: it is
`(1/i) log (e^{iX} e^{iY})`, the logarithm of a unitary matrix (`lem:product` of the Core). -/
theorem isSelfAdjoint_psi {X Y : Mat} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hX₁ : ‖X‖ ≤ 1 / 64) (hY₁ : ‖Y‖ ≤ 1 / 64) : IsSelfAdjoint (psi X Y) := by
  have hn : ‖psi X Y‖ < 1 / 4 :=
    (LatticeKappa.norm_psi_le' (by linarith) (by linarith)).trans_lt
      (by nlinarith [norm_nonneg X, norm_nonneg Y])
  have hexp : exp (Complex.I • psi X Y) = exp (Complex.I • X) * exp (Complex.I • Y) :=
    exp_I_psi (by linarith [Real.log_two_gt_d9])
  have hW : exp (Complex.I • psi X Y) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [hexp]
    exact Submonoid.mul_mem _ (isU_expU_I_smul hX) (isU_expU_I_smul hY)
  have hlog : LogM (exp (Complex.I • psi X Y)) = Complex.I • psi X Y :=
    LogM_exp (by rw [CoreLean.norm_I_smul]; linarith [Real.log_two_gt_d9])
  have h := conjTranspose_neg_I_smul_LogM hW
    (norm_exp_sub_one_lt_one (by rw [CoreLean.norm_I_smul]; linarith [Real.log_two_gt_d9]))
    (by rwa [hlog, CoreLean.norm_I_smul])
  rwa [hlog, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg] at h

/-- **`e^{iZ}` against `e^{iX} e^{iY}`** for self-adjoint matrices with `‖X‖, ‖Y‖ ≤ 1/64`:
`‖e^{iZ} - e^{iX} e^{iY}‖ ≤ ‖Z - X - Y‖ + 256 ‖X‖ ‖Y‖` (`lem:product` of the Core:
`e^{iX} e^{iY} = e^{iΨ(X, Y)}` with a self-adjoint `Ψ(X, Y)`). -/
theorem norm_expU_sub_expU_mul_expU_le {X Y Z : Mat} (hX : IsSelfAdjoint X) (hY : IsSelfAdjoint Y)
    (hZ : IsSelfAdjoint Z) (hX₁ : ‖X‖ ≤ 1 / 64) (hY₁ : ‖Y‖ ≤ 1 / 64) :
    ‖(expU (Complex.I • Z) : Mat) - (expU (Complex.I • X) * expU (Complex.I • Y) : GLN)‖ ≤
      ‖Z - X - Y‖ + 256 * (‖X‖ * ‖Y‖) := by
  have hψ := norm_psi_sub_add_le (Y := X) (Z := Y) (by linarith) (by linarith)
  rw [LatticeKappa.expU_mul_expU (by linarith [Real.log_two_gt_d9])]
  calc _ ≤ ‖Z - psi X Y‖ := norm_expU_sub_expU_le hZ (isSelfAdjoint_psi hX hY hX₁ hY₁)
    _ = ‖(Z - X - Y) - (psi X Y - X - Y)‖ := by congr 1; abel
    _ ≤ ‖Z - X - Y‖ + ‖psi X Y - X - Y‖ := norm_sub_le _ _
    _ ≤ _ := by gcongr; linarith

/-! ### The logarithm -/

/-- `e^{i (1/i) log W} = W` for `‖W - 1‖ < 1` (`lem:logarithm`(i) of the Core).  Upstream has the
same lemma, as `CoreLean.MeanTransports.expU_I_log` (`UnitLatticeIVIso.lean`), in a file on the
propagators which is not imported here. -/
theorem expU_I_smul_logM {W : GLN} (hW : ‖(W : Mat) - 1‖ < 1) :
    expU (Complex.I • ((1 / Complex.I : ℂ) • LogM (W : Mat))) = W := by
  refine Units.ext ?_
  rw [expU_val, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul]
  exact exp_LogM hW

end CoreLean
