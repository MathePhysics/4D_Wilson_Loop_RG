module

public import CoreLean.WilsonLoop.Core.StencilBlochVertices
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.FiniteDimension

/-!
# Uniform bounds for the derivatives of a fixed stencil

## Main statements

* `norm_blochValue_le` bounds evaluation of a Bloch wave.
* `exists_norm_stencilBlochSymbol_le` bounds both derivatives by one constant.

## Implementation notes

In Supplement `S-prop:top-level` (d) the coarse derivative, at unit spacing, is a fixed
bond-local stencil on a one-site cell. The first and second derivatives of any such stencil
are bounded in terms of the cell amplitudes, uniformly in both momenta. The phases in
the readings of the field and in the slots of the coefficients have modulus one.

## References

Supplement `S-prop:top-level` (d), `S-eq:top-vertices`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

local notation "op" T:max => LinearMap.toContinuousLinearMap T

/-- A Bloch reading costs at most one copy of the supremum norm per cell coordinate. -/
theorem norm_blochValue_le {d : ℕ} {Dc D V : Type*} [Fintype Dc] [DecidableEq D]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (s : ℕ) (o : Dc → Fin d → ℤ) (π : Dc → D)
    (z : Fin d → ℤ) (d₀ : D) (p : EuclideanSpace ℝ (Fin d)) (u : Dc → V) :
    ‖blochValue s o π z d₀ p u‖ ≤ Fintype.card Dc * ‖u‖ := by
  rw [blochValue_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ‖u‖) ?_).trans_eq (by simp))
  intro b _
  split
  · rw [norm_smul, intPhase, Complex.norm_exp, Complex.mul_re]
    simpa using norm_le_pi_norm u b
  · simp

variable {D D' Dc Dc' Dz J P E E' V₀ W₀ V' W' : Type*} [Fintype Dc] [Fintype Dc'] [Fintype Dz]
  [Fintype D] [Fintype P] [Fintype J] [DecidableEq D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [FiniteDimensional ℂ E'] [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [NormedAddCommGroup V'] [NormedSpace ℂ V']
  [FiniteDimensional ℂ V'] [NormedAddCommGroup W'] [NormedSpace ℂ W']
  (s : ℕ) (eE : RealForm E E') (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W')
  (o : Dc → Fin 4 → ℤ) (π : Dc → D) (o' : Dc' → Fin 4 → ℤ) (π' : Dc' → D')
  (oz : Dz → Fin 4 → ℤ) (πz : Dz → Fin 4 × Unit)
  (v : P → Fin 4 → ℤ) (κ : J → Fin 4) (w : J → Fin 4 → ℤ)
  (C : P → D' → D → (J → E) → V₀ →L[ℝ] W₀)

/-- Uniform bounds for the linear and bilinear Bloch vertices of a fixed bond stencil. -/
theorem exists_norm_stencilBlochSymbol_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q p : EuclideanSpace ℝ (Fin 4),
      (∀ ε u, ‖op (stencilBlochSymbol eE e₀ e₀' π' C
        (stencilReading s o π o' v) (stencilSlots s oz πz o' κ w) ε q p u)‖ ≤ K * ‖u‖) ∧
      ∀ u u', ‖op (stencilBlochSymbol₂ eE e₀ e₀' π' C
        (stencilReading s o π o' v) (stencilSlots s oz πz o' κ w) q p u u')‖ ≤ K * ‖u‖ * ‖u'‖ := by
  let R := stencilReading (V' := V') s o π o' v
  let S := stencilSlots (E' := E') s oz πz o' κ w
  have hR (q) : ‖op (R q)‖ ≤ Fintype.card Dc :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ ↦ norm_blochValue_le ..
  have hS (p u) : ‖S p u‖ ≤ Fintype.card Dz * ‖u‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ ↦ norm_blochValue_le ..
  let T := op (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ stencilContract eE e₀ e₀' π' C)
  let U := op (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    (LinearMap.llcomp ℂ _ _ _ LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      stencilContract₂ eE e₀ e₀' π' C))
  refine ⟨max (‖T‖ * Fintype.card Dz * Fintype.card Dc)
    (‖U‖ * Fintype.card Dz ^ 2 * Fintype.card Dc), by positivity, fun q p ↦ ⟨?_, ?_⟩⟩
  · intro ε u
    refine (ContinuousLinearMap.opNorm_comp_le (T (S (ε • p) u)) (op (R q))).trans ?_
    refine (mul_le_mul ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hS _ _) (norm_nonneg _))) (hR q) (norm_nonneg _)
      (by positivity)).trans ?_
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg u))
  · intro u u'
    refine (ContinuousLinearMap.opNorm_comp_le (U (S (-p) u) (S p u')) (op (R q))).trans ?_
    refine (mul_le_mul ((U _).le_opNorm _) (hR q) (norm_nonneg _) (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u)) (norm_nonneg u'))
    refine le_trans (b := ‖U‖ * (Fintype.card Dz * ‖u‖) * (Fintype.card Dz * ‖u'‖) *
      Fintype.card Dc) ?_ (le_of_eq (by ring))
    gcongr
    · exact (U.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hS _ _) (norm_nonneg _))
    · exact hS _ _

end CoreLean.WilsonLoop
