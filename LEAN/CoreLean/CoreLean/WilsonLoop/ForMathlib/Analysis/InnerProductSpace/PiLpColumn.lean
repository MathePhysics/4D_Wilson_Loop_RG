module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PhaseSum

/-!
# The columns of an operator between `ℓ²` functions on finite sets

An operator `T` between the `ℓ²` functions on two finite sets acts also on the `ℓ¹` functions, with
the largest sum of the norms of the entries of a column as its norm.  By duality the transpose of
`T` is bounded by the same number in the norm of the supremum
(`PiLp.norm_adjoint_apply_le_columnL`).
The change of the norm `PiLp.columnL` is a continuous linear map, compatible with composition, so
derivatives pass through it.

## Main definitions

* `PiLp.columnL`: an operator between `ℓ²` functions as an operator between the `ℓ¹` functions.

## Main statements

* `PiLp.columnL_comp`, `PiLp.columnL_id`.
* `PiLp.norm_columnL_blockL_le`: the bound by the sums over the columns.
* `PiLp.norm_adjoint_apply_le_columnL`: the bound of the adjoint in the norm of the supremum.
* `norm_columnL_phaseSum_le`, `norm_columnL_fderiv_phaseSum_apply_le`: the bounds of a finite sum of
  phases and of its derivative.
-/

@[expose] public section

open Finset

noncomputable section

variable {D D' D'' V W U : Type*} [Fintype D] [Fintype D'] [Fintype D''] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup U]
  [InnerProductSpace ℂ U]

namespace PiLp

/-- **An operator between the `ℓ²` functions on two finite sets as an operator between the `ℓ¹`
functions.** -/
def columnL : (PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W) ≃L[ℂ]
    PiLp 1 (fun _ : D ↦ V) →L[ℂ] PiLp 1 fun _ : D' ↦ W :=
  ((PiLp.continuousLinearEquiv 2 ℂ fun _ : D ↦ V).trans
    (PiLp.continuousLinearEquiv 1 ℂ fun _ : D ↦ V).symm).arrowCongr
      ((PiLp.continuousLinearEquiv 2 ℂ fun _ : D' ↦ W).trans
        (PiLp.continuousLinearEquiv 1 ℂ fun _ : D' ↦ W).symm)

omit [Fintype D] in
@[simp]
theorem columnL_apply_apply (T : PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W)
    (f : PiLp 1 fun _ : D ↦ V) (d' : D') :
    columnL T f d' = T (WithLp.toLp 2 (WithLp.ofLp f)) d' :=
  rfl

omit [Fintype D] in
theorem columnL_comp (S : PiLp 2 (fun _ : D' ↦ W) →L[ℂ] PiLp 2 fun _ : D'' ↦ U)
    (T : PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W) :
    columnL (S ∘L T) = columnL S ∘L columnL T :=
  rfl

@[simp]
theorem columnL_id : columnL (.id ℂ (PiLp 2 fun _ : D ↦ V)) = .id ℂ (PiLp 1 fun _ : D ↦ V) :=
  rfl

/-- **The bound of an operator on the `ℓ¹` functions** by the sums of the norms of its entries over
the columns. -/
theorem norm_columnL_blockL_le {K : D' → D → V →L[ℂ] W} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ d, ∑ d', ‖K d' d‖ ≤ B) : ‖columnL (blockL K)‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB0 fun f ↦ ?_
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, mul_sum]
  calc ∑ d', ‖columnL (blockL K) f d'‖ ≤ ∑ d', ∑ d, ‖K d' d‖ * ‖f d‖ := by
        refine sum_le_sum fun d' _ ↦ ?_
        rw [columnL_apply_apply, blockL_apply]
        exact (norm_sum_le _ _).trans (sum_le_sum fun d _ ↦ (K d' d).le_opNorm _)
    _ = ∑ d, (∑ d', ‖K d' d‖) * ‖f d‖ := by
        rw [sum_comm]
        exact sum_congr rfl fun d _ ↦ (sum_mul _ _ _).symm
    _ ≤ ∑ d, B * ‖f d‖ := by gcongr with d; exact hB d

/-- **The transpose is bounded in the norm of the supremum** by the norm of the operator on the
`ℓ¹` functions. -/
theorem norm_adjoint_apply_le_columnL [CompleteSpace V] [CompleteSpace W]
    (T : PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W) {g : PiLp 2 fun _ : D' ↦ W} {M : ℝ}
    (hM : ∀ d', ‖g d'‖ ≤ M) (d : D) :
    ‖ContinuousLinearMap.adjoint T g d‖ ≤ ‖columnL T‖ * M := by
  classical
  by_cases hD : IsEmpty D'
  · have hg : g = 0 := PiLp.ext fun d' ↦ hD.elim d'
    have hT : columnL T = 0 := ContinuousLinearMap.ext fun f ↦ PiLp.ext fun d' ↦ hD.elim d'
    simp [hg, hT]
  obtain ⟨d₀⟩ := not_isEmpty_iff.1 hD
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM d₀)
  let v := ContinuousLinearMap.adjoint T g d
  have hv : inner ℂ v v = inner ℂ g (T (PiLp.single 2 d v)) := by
    rw [← ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply,
      Finset.sum_eq_single d (fun i _ hi ↦ by simp [hi]) (by simp)]
    simp [v]
  have h1 : ‖v‖ * ‖v‖ ≤ ‖columnL T‖ * M * ‖v‖ := by
    rw [show ‖v‖ * ‖v‖ = ‖inner ℂ v v‖ by rw [inner_self_eq_norm_sq_to_K]; simp [sq], hv,
      PiLp.inner_apply]
    calc ‖∑ d', inner ℂ (g d') (T (PiLp.single 2 d v) d')‖ ≤
          ∑ d', M * ‖columnL T (PiLp.single 1 d v) d'‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun d' _ ↦ (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hM d') (norm_nonneg _)))
      _ = M * ‖columnL T (PiLp.single 1 d v)‖ := by rw [← mul_sum, PiLp.norm_eq_of_L1]
      _ ≤ M * (‖columnL T‖ * ‖PiLp.single 1 d v‖) := by gcongr; exact (columnL T).le_opNorm _
      _ = ‖columnL T‖ * M * ‖v‖ := by rw [PiLp.norm_single]; ring
  rcases (norm_nonneg v).eq_or_lt with h | h
  · exact h.symm.trans_le (by positivity)
  · exact le_of_mul_le_mul_right h1 h

end PiLp

open PiLp

section Deriv

/-- `PiLp.columnL` as a real linear map. -/
private def columnRL : (PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W) ≃L[ℝ]
    PiLp 1 (fun _ : D ↦ V) →L[ℂ] PiLp 1 fun _ : D' ↦ W :=
  { columnL.toLinearEquiv.restrictScalars ℝ with
    continuous_toFun := columnL.continuous
    continuous_invFun := columnL.symm.continuous }

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T : P → PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W} {p : P}

set_option linter.unusedFintypeInType false in
/-- A family of operators is differentiable if and only if it is on the `ℓ¹` functions. -/
theorem differentiableAt_columnL_iff :
    DifferentiableAt ℝ (fun p ↦ PiLp.columnL (T p)) p ↔ DifferentiableAt ℝ T p := by
  exact columnRL.comp_differentiableAt_iff (f := T)

set_option linter.unusedFintypeInType false in
theorem fderiv_columnL_apply (u : P) :
    fderiv ℝ (fun p ↦ PiLp.columnL (T p)) p u = PiLp.columnL (fderiv ℝ T p u) := by
  exact congr($(columnRL.comp_fderiv (f := T) (x := p)) u)

end Deriv

variable {P R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype R]
  {θ : R → D' → D → StrongDual ℝ P} {K : R → D' → D → V →L[ℂ] W} {p : P} {B : ℝ}

/-- **The bound of a finite sum of phases on the `ℓ¹` functions** by the sums over the columns. -/
theorem norm_columnL_phaseSum_le (hB0 : 0 ≤ B) (hB : ∀ d, ∑ d', ∑ r, ‖K r d' d‖ ≤ B) :
    ‖columnL (phaseSum θ K p)‖ ≤ B :=
  norm_columnL_blockL_le hB0 fun d ↦ (sum_le_sum fun d' _ ↦ norm_sum_exp_smul_le d' d).trans (hB d)

/-- **The bound of the derivative of a finite sum of phases on the `ℓ¹` functions**: `ρ B ‖v‖`, if
the functionals of the entries which do not vanish have norms at most `ρ`. -/
theorem norm_columnL_fderiv_phaseSum_apply_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hθ : ∀ r d' d, K r d' d ≠ 0 → ‖θ r d' d‖ ≤ ρ) (hB0 : 0 ≤ B)
    (hB : ∀ d, ∑ d', ∑ r, ‖K r d' d‖ ≤ B) (v : P) :
    ‖columnL (fderiv ℝ (phaseSum θ K) p v)‖ ≤ ρ * B * ‖v‖ := by
  rw [fderiv_phaseSum_apply]
  refine (norm_columnL_phaseSum_le (B := ρ * ‖v‖ * B) (by positivity) fun d ↦ ?_).trans_eq
    (by ring)
  refine (sum_le_sum fun d' _ ↦ sum_le_sum fun r _ ↦
    norm_I_mul_smul_le hθ r d' d v).trans ?_
  simp only [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hB d) (by positivity)
