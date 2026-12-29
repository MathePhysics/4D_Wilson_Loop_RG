module

public import CoreLean.WilsonLoop.Core.BoxStencilTwist
public import CoreLean.WilsonLoop.Core.TowerCurvatureSymbol
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Bounds of the symbols of the gradient and of the curvature on boxes

The symbols of the gradient at the spacing `a` (`boxGradientSymbol`) and of the curvature at the
spacing `1` (`boxCurvatureSymbol`) on the boxes `{0, …, s - 1}^4` are those of stencils with real
coefficients. The test of Schur (`Core/BoxStencilTwist.lean`) bounds them in the `ℓ²` norms of the
boxes by `4 / |a|` and `8`, and their derivatives in the momentum, on the periodic parts of the
Bloch fields, by `8 / (|a| s)` and `16 / s`.

## Main statements

* `norm_cellL_boxStencilSymbol_smul_id_le`, `norm_fderiv_phaseTwist_boxStencilSymbol_smul_id_le`:
  the bounds of a stencil with real coefficients.
* `norm_fderiv_phaseTwist_comp_funLeft_snd_le`: fields with one component.
* `norm_cellL_boxCurvatureSymbol_le`, `norm_fderiv_phaseTwist_boxCurvatureSymbol_le`,
  `norm_cellL_boxGradientSymbol_le`, `norm_fderiv_phaseTwist_boxGradientSymbol_le`.

## References

* Supplement `S-sec:symbols` ("Symbols"), the proof of `S-prop:current-terms` (d) ("bounded with
  bounded `q`-derivatives uniformly in `k`").
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup V] [Module ℂ V] (e : RealForm E V) {s : ℕ} [NeZero s]

/-! ### Stencils with real coefficients on the boxes -/

section Scalar

variable {R ι ι' : Type*} [Fintype R] [Fintype ι] [Fintype ι'] {v : R → Fin 4 → ℤ}
  {k : R → ι' → ι → ℝ} {M N : ℝ}

/-- **The bound of a stencil with real coefficients between the fields on the boxes**, by the sums
of the coefficients over the rows and the columns. -/
theorem norm_cellL_boxStencilSymbol_smul_id_le (hM0 : 0 ≤ M) (hM : ∀ i', ∑ r, ∑ i, |k r i' i| ≤ M)
    (hN : ∀ i, ∑ r, ∑ i', |k r i' i| ≤ N) (p : EuclideanSpace ℝ (Fin 4)) :
    ‖e.cellL e (boxStencilSymbol s Prod.fst (fun (b : ι' × (Fin 4 → Fin s)) μ ↦ (b.2 μ : ℤ)) v
      (fun r i' i ↦ k r i' i • (LinearMap.id : V →ₗ[ℂ] V)) p)‖ ≤ √(M * N) := by
  refine norm_cellL_boxStencilSymbol_le e e hM0 (fun b ↦ ?_) (fun a ↦ ?_) p
  · exact (sum_le_sum fun r _ ↦ sum_le_sum fun i _ ↦ e.norm_valueL_smul_id_le _).trans (hM b.1)
  · refine (le_of_eq ?_).trans ((sum_le_sum fun r _ ↦ sum_le_sum fun i _ ↦
      e.norm_valueL_smul_id_le _).trans (hN a.1))
    simpa using sum_norm_boxStencilEntry_col e e (v := v)
      (A := fun r i' i ↦ k r i' i • (LinearMap.id : V →ₗ[ℂ] V)) 0 a

/-- **The bound of its derivative on the periodic parts of the fields**: smaller by the range of
the stencil over the side of the box. -/
theorem norm_fderiv_phaseTwist_boxStencilSymbol_smul_id_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hv : ∀ r μ, |(v r μ : ℝ)| ≤ ρ) (hM0 : 0 ≤ M) (hM : ∀ i', ∑ r, ∑ i, |k r i' i| ≤ M)
    (hN : ∀ i, ∑ r, ∑ i', |k r i' i| ≤ N) (p u : EuclideanSpace ℝ (Fin 4)) :
    ‖fderiv ℝ (phaseTwist (fun b : ι' × (Fin 4 → Fin s) ↦ boxPosition s b.2)
        (fun a : ι × (Fin 4 → Fin s) ↦ boxPosition s a.2) fun p ↦ e.cellL e
          (boxStencilSymbol s Prod.fst (fun (b : ι' × (Fin 4 → Fin s)) μ ↦ (b.2 μ : ℤ)) v
            (fun r i' i ↦ k r i' i • (LinearMap.id : V →ₗ[ℂ] V)) p)) p u‖ ≤
      2 * (ρ / s) * √(M * N) * ‖u‖ := by
  have h := norm_fderiv_phaseTwist_boxStencilSymbol_le (d := 4) (s := s) (v := v) (c := 0) e e
    (x := fun b : ι' × (Fin 4 → Fin s) ↦ boxPosition s b.2) (pr := Prod.fst)
    (y := fun (b : ι' × (Fin 4 → Fin s)) μ ↦ (b.2 μ : ℤ))
    (A := fun r i' i ↦ k r i' i • (LinearMap.id : V →ₗ[ℂ] V)) hρ (by simpa using hv) hM0
    (fun b ↦ by simp [boxPosition])
    (fun b ↦ (sum_le_sum fun r _ ↦ sum_le_sum fun i _ ↦ e.norm_valueL_smul_id_le _).trans
      (hM b.1)) (fun a ↦ (le_of_eq ?_).trans ((sum_le_sum fun r _ ↦ sum_le_sum fun i _ ↦
        e.norm_valueL_smul_id_le _).trans (hN a.1))) p u
  · refine h.trans_eq ?_
    rw [show √((4 : ℕ) : ℝ) = 2 by rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]]
  · simpa using sum_norm_boxStencilEntry_col e e (v := v)
      (A := fun r i' i ↦ k r i' i • (LinearMap.id : V →ₗ[ℂ] V)) 0 a

end Scalar

/-! ### Fields with one component -/

omit [NeZero s] in
theorem cellL_funLeft_snd_apply (f : PiLp 2 fun _ : Fin 4 → Fin s ↦ e.WithInner)
    (a : Unit × (Fin 4 → Fin s)) :
    e.cellL e (LinearMap.funLeft ℂ V (Prod.snd : Unit × (Fin 4 → Fin s) → _)) f a = f a.2 :=
  rfl

omit [NeZero s] in
/-- Reading the fields on the boxes as fields with one component does not increase the norm. -/
theorem norm_cellL_funLeft_snd_le :
    ‖e.cellL e (LinearMap.funLeft ℂ V (Prod.snd : Unit × (Fin 4 → Fin s) → _))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ le_of_sq_le_sq ?_ (by positivity)
  rw [one_mul, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  simp [LinearMap.funLeft_apply]

omit [NeZero s] in
/-- Reading the fields on the boxes as fields with one component does not change the phases. -/
theorem phaseTwist_cellL_funLeft_snd :
    phaseTwist (fun a : Unit × (Fin 4 → Fin s) ↦ boxPosition s a.2) (boxPosition s)
        (fun _ ↦ e.cellL e (LinearMap.funLeft ℂ V (Prod.snd : Unit × (Fin 4 → Fin s) → _))) =
      fun _ ↦ e.cellL e (LinearMap.funLeft ℂ V (Prod.snd : Unit × (Fin 4 → Fin s) → _)) := by
  refine funext fun p ↦ ContinuousLinearMap.ext fun f ↦ PiLp.ext fun a ↦ ?_
  rw [phaseTwist_apply, phaseIsometry_symm, phaseIsometry_apply, cellL_funLeft_snd_apply,
    cellL_funLeft_snd_apply, phaseIsometry_apply, smul_smul, ← Complex.exp_add]
  simp

omit [NeZero s] in
/-- **A family of operators on the fields with one component, read on the fields on the boxes**:
its derivative on the periodic parts is not larger. -/
theorem norm_fderiv_phaseTwist_comp_funLeft_snd_le {D' F W : Type*} [Fintype D']
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [AddCommGroup W] [Module ℂ W] {f : RealForm F W}
    {x : D' → StrongDual ℝ (EuclideanSpace ℝ (Fin 4))}
    {S : EuclideanSpace ℝ (Fin 4) → (PiLp 2 fun _ : Unit × (Fin 4 → Fin s) ↦ e.WithInner) →L[ℂ]
      PiLp 2 fun _ : D' ↦ f.WithInner} {p : EuclideanSpace ℝ (Fin 4)}
    (hS : DifferentiableAt ℝ
      (phaseTwist x (fun a : Unit × (Fin 4 → Fin s) ↦ boxPosition s a.2) S) p)
    (u : EuclideanSpace ℝ (Fin 4)) :
    ‖fderiv ℝ (phaseTwist x (boxPosition s) fun p ↦
        S p ∘L e.cellL e (LinearMap.funLeft ℂ V Prod.snd)) p u‖ ≤
      ‖fderiv ℝ (phaseTwist x (fun a : Unit × (Fin 4 → Fin s) ↦ boxPosition s a.2) S) p u‖ := by
  rw [phaseTwist_comp (φ' := fun a : Unit × (Fin 4 → Fin s) ↦ boxPosition s a.2),
    phaseTwist_cellL_funLeft_snd]
  refine (norm_fderiv_clm_comp_restrictScalars_apply_le hS (differentiableAt_const _) u).trans ?_
  rw [fderiv_const_apply, zero_apply, norm_zero, mul_zero, zero_add]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_cellL_funLeft_snd_le e)

/-- The shifts of the gradient and of the curvature have range `1`. -/
theorem abs_unitShift_le (r : Option (Fin 4)) (μ : Fin 4) : |(unitShift 1 r μ : ℝ)| ≤ 1 := by
  rcases r with _ | ρ
  · simp [unitShift]
  · rcases eq_or_ne μ ρ with rfl | h <;> simp [unitShift, *]

/-! ### The curvature -/

theorem sum_abs_d1Coeff_row (b : Fin 4 × Fin 4) : ∑ r, ∑ i, |d1Coeff r b i| ≤ 4 := by
  obtain ⟨μ, ν⟩ := b
  fin_cases μ <;> fin_cases ν <;>
    simp [Fintype.sum_option, Fin.sum_univ_four, d1Coeff] <;> norm_num

theorem sum_abs_d1Coeff_col (i : Fin 4) : ∑ r, ∑ b, |d1Coeff r b i| ≤ 16 := by
  fin_cases i <;>
    simp [Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_four, d1Coeff] <;> norm_num

/-- The symbol of the curvature as that of its stencil. -/
theorem boxCurvatureSymbol_eq_boxStencilSymbol (p : EuclideanSpace ℝ (Fin 4)) :
    (boxCurvatureSymbol s 1 p : (Fin 4 × (Fin 4 → Fin s) → V) →ₗ[ℂ] _) =
      boxStencilSymbol s Prod.fst (fun (b : (Fin 4 × Fin 4) × (Fin 4 → Fin s)) μ ↦ (b.2 μ : ℤ))
        (unitShift 1) (fun r b i ↦ d1Coeff r b i • (LinearMap.id : V →ₗ[ℂ] V)) p := by
  have h := boxStencilSymbol_unitShift_d1Coeff (V := V) s 1 p
  simp only [inv_one, one_smul, Complex.ofReal_one] at h
  exact h.symm

/-- **The symbol of the curvature is bounded** by `8`. -/
theorem norm_cellL_boxCurvatureSymbol_le (p : EuclideanSpace ℝ (Fin 4)) :
    ‖e.cellL e (boxCurvatureSymbol s 1 p : (Fin 4 × (Fin 4 → Fin s) → V) →ₗ[ℂ] _)‖ ≤ 8 := by
  rw [boxCurvatureSymbol_eq_boxStencilSymbol]
  refine (norm_cellL_boxStencilSymbol_smul_id_le e (M := 4) (N := 16) (by norm_num)
    sum_abs_d1Coeff_row sum_abs_d1Coeff_col p).trans_eq ?_
  rw [show (4 : ℝ) * 16 = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **The derivative of the symbol of the curvature on the periodic parts of the fields** is at most
`16 / s`, `s` the side of the box. -/
theorem norm_fderiv_phaseTwist_boxCurvatureSymbol_le (p u : EuclideanSpace ℝ (Fin 4)) :
    ‖fderiv ℝ (phaseTwist (fun b : (Fin 4 × Fin 4) × (Fin 4 → Fin s) ↦ boxPosition s b.2)
        (fun a : Fin 4 × (Fin 4 → Fin s) ↦ boxPosition s a.2) fun p ↦ e.cellL e
          (boxCurvatureSymbol s 1 p : (Fin 4 × (Fin 4 → Fin s) → V) →ₗ[ℂ] _)) p u‖ ≤
      16 / s * ‖u‖ := by
  simp only [boxCurvatureSymbol_eq_boxStencilSymbol]
  refine (norm_fderiv_phaseTwist_boxStencilSymbol_smul_id_le e (M := 4) (N := 16) zero_le_one
    abs_unitShift_le (by norm_num) sum_abs_d1Coeff_row sum_abs_d1Coeff_col p u).trans_eq ?_
  rw [show (4 : ℝ) * 16 = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring

/-! ### The gradient -/

theorem sum_abs_d0Coeff_row (a : ℝ) (μ : Fin 4) :
    ∑ r, ∑ i, |(a⁻¹ • d0Coeff) r μ i| ≤ 2 * |a|⁻¹ := by
  fin_cases μ <;> simp [Fintype.sum_option, Fin.sum_univ_four, d0Coeff] <;> linarith

theorem sum_abs_d0Coeff_col (a : ℝ) (i : Unit) :
    ∑ r, ∑ μ, |(a⁻¹ • d0Coeff) r μ i| ≤ 8 * |a|⁻¹ := by
  simp [Fintype.sum_option, Fin.sum_univ_four, d0Coeff]
  linarith

/-- The symbol of the gradient as that of its stencil on the fields with one component. -/
theorem cellL_boxGradientSymbol (a : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    e.cellL e (boxGradientSymbol s (a : ℂ) p : ((Fin 4 → Fin s) → V) →ₗ[ℂ] _) =
      e.cellL e (boxStencilSymbol s Prod.fst (fun (b : Fin 4 × (Fin 4 → Fin s)) μ ↦ (b.2 μ : ℤ))
        (unitShift 1) (fun r μ i ↦ (a⁻¹ • d0Coeff) r μ i • (LinearMap.id : V →ₗ[ℂ] V)) p) ∘L
        e.cellL e (LinearMap.funLeft ℂ V Prod.snd) := by
  rw [← RealForm.cellL_comp, boxStencilSymbol_unitShift_d0Coeff]

private theorem sqrt_grad (a : ℝ) : √(2 * |a|⁻¹ * (8 * |a|⁻¹)) = 4 * |a|⁻¹ := by
  rw [show 2 * |a|⁻¹ * (8 * |a|⁻¹) = (4 * |a|⁻¹) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- **The symbol of the gradient at the spacing `a` is bounded** by `4 / |a|`. -/
theorem norm_cellL_boxGradientSymbol_le (a : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    ‖e.cellL e (boxGradientSymbol s (a : ℂ) p : ((Fin 4 → Fin s) → V) →ₗ[ℂ] _)‖ ≤ 4 * |a|⁻¹ := by
  rw [cellL_boxGradientSymbol]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [← mul_one (4 * |a|⁻¹), ← sqrt_grad]
  exact mul_le_mul (norm_cellL_boxStencilSymbol_smul_id_le e (by positivity)
    (sum_abs_d0Coeff_row a) (sum_abs_d0Coeff_col a) p) (norm_cellL_funLeft_snd_le e)
    (norm_nonneg _) (Real.sqrt_nonneg _)

/-- **The derivative of the symbol of the gradient on the periodic parts of the fields** is at most
`8 / (|a| s)`, `s` the side of the box. -/
theorem norm_fderiv_phaseTwist_boxGradientSymbol_le (a : ℝ) (p u : EuclideanSpace ℝ (Fin 4)) :
    ‖fderiv ℝ (phaseTwist (fun b : Fin 4 × (Fin 4 → Fin s) ↦ boxPosition s b.2) (boxPosition s)
        fun p ↦ e.cellL e (boxGradientSymbol s (a : ℂ) p :
          ((Fin 4 → Fin s) → V) →ₗ[ℂ] _)) p u‖ ≤ 8 * |a|⁻¹ / s * ‖u‖ := by
  simp only [cellL_boxGradientSymbol]
  refine (norm_fderiv_phaseTwist_comp_funLeft_snd_le e
    (differentiable_phaseTwist_cellL_boxStencilSymbol e e _ p) u).trans
      ((norm_fderiv_phaseTwist_boxStencilSymbol_smul_id_le e zero_le_one abs_unitShift_le
        (by positivity) (sum_abs_d0Coeff_row a) (sum_abs_d0Coeff_col a) p u).trans_eq ?_)
  rw [sqrt_grad]
  ring

end CoreLean.WilsonLoop
