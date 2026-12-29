module

public import CoreLean.WilsonLoop.Core.PointwiseVertices

/-!
# Bounded functions of the momentum

A vertex of the multiplication by a field is a function of the external momentum `p` alone
(Supplement `S-prop:current-terms`(d)).  Such a function serves in the one-loop integrals if it is
periodic and differentiable, and bounded with its derivative at every momentum.  This file collects
these four properties and the rules of the calculus: sums, linear maps, products and the reflection
`p ↦ -p`.

## Main definitions

* `IsBoundedMomentumFunction g M`: periodic and differentiable, `g` and `g'` bounded by `M`.

## Main statements

* `IsBoundedMomentumFunction.bilinear`: products.
* `IsBoundedMomentumFunction.isOneLoopTorusSymbol`: a one-loop symbol of the degree `0`.
* `IsBoundedFieldSymbol.isBoundedMomentumFunction`: the values of a bounded symbol.

## References

* Supplement `S-prop:current-terms`(d).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

/-- **A bounded function of the momentum**: `g` is periodic and differentiable, and `g` and its
derivative are bounded by `M` at every momentum. -/
structure IsBoundedMomentumFunction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℝ (Fin 4) → F) (M : ℝ) : Prop where
  periodic : MomentumPeriodic g
  differentiable : Differentiable ℝ g
  norm_le : ∀ p, ‖g p‖ ≤ M
  norm_fderiv_le : ∀ p, ‖fderiv ℝ g p‖ ≤ M

/-- The derivative of a product of two functions, in norm. -/
private theorem norm_fderiv_bilinear_le {X F G H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (L : F →L[ℝ] G →L[ℝ] H) {f : X → F} {g : X → G}
    {p : X} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    ‖fderiv ℝ (fun p ↦ L (f p) (g p)) p‖ ≤
      ‖L‖ * ‖f p‖ * ‖fderiv ℝ g p‖ + ‖L‖ * ‖fderiv ℝ f p‖ * ‖g p‖ := by
  rw [L.fderiv_of_bilinear hf hg]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((L.precompR X).le_opNorm₂ _ _).trans (by gcongr; exact L.norm_precompR_le X)
  · exact ((L.precompL X).le_opNorm₂ _ _).trans (by gcongr; exact L.norm_precompL_le X)

namespace IsBoundedMomentumFunction

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : EuclideanSpace ℝ (Fin 4) → F} {g : EuclideanSpace ℝ (Fin 4) → G} {M M' : ℝ}

theorem nonneg (hf : IsBoundedMomentumFunction f M) : 0 ≤ M :=
  (norm_nonneg _).trans (hf.norm_le 0)

/-- A function of the external momentum alone is a one-loop symbol of the degree `0`. -/
theorem isOneLoopTorusSymbol (hf : IsBoundedMomentumFunction f M) :
    IsOneLoopTorusSymbol 0 M fun _ p : EuclideanSpace ℝ (Fin 4) ↦ f p :=
  isOneLoopTorusSymbol_external hf.periodic hf.differentiable hf.norm_le hf.norm_fderiv_le

/-- The bound may be enlarged. -/
theorem mono (hf : IsBoundedMomentumFunction f M) (h : M ≤ M') : IsBoundedMomentumFunction f M' :=
  ⟨hf.1, hf.2, fun p ↦ (hf.3 p).trans h, fun p ↦ (hf.4 p).trans h⟩

theorem add {f' : EuclideanSpace ℝ (Fin 4) → F} (hf : IsBoundedMomentumFunction f M)
    (hf' : IsBoundedMomentumFunction f' M') :
    IsBoundedMomentumFunction (fun p ↦ f p + f' p) (M + M') where
  periodic ℓ hℓ p := by simp only [hf.periodic ℓ hℓ p, hf'.periodic ℓ hℓ p]
  differentiable := hf.differentiable.add hf'.differentiable
  norm_le p := (norm_add_le _ _).trans (add_le_add (hf.norm_le p) (hf'.norm_le p))
  norm_fderiv_le p := by
    rw [fderiv_fun_add (hf.differentiable p) (hf'.differentiable p)]
    exact (norm_add_le _ _).trans (add_le_add (hf.norm_fderiv_le p) (hf'.norm_fderiv_le p))

theorem clm_comp (hf : IsBoundedMomentumFunction f M) (L : F →L[ℝ] G) {C : ℝ} (hL : ‖L‖ ≤ C) :
    IsBoundedMomentumFunction (fun p ↦ L (f p)) (C * M) where
  periodic ℓ hℓ p := by simp only [hf.periodic ℓ hℓ p]
  differentiable := L.differentiable.comp hf.differentiable
  norm_le p := (L.le_of_opNorm_le hL _).trans
    (mul_le_mul_of_nonneg_left (hf.norm_le p) ((norm_nonneg _).trans hL))
  norm_fderiv_le p := by
    refine (congrArg _ (L.hasFDerivAt.comp p (hf.differentiable p).hasFDerivAt).fderiv).trans_le ?_
    exact (L.opNorm_comp_le _).trans (mul_le_mul hL (hf.norm_fderiv_le p) (norm_nonneg _)
      ((norm_nonneg _).trans hL))

/-- **The product**: the bound `2` counts the two terms of the derivative. -/
theorem bilinear (hf : IsBoundedMomentumFunction f M) (hg : IsBoundedMomentumFunction g M')
    (L : F →L[ℝ] G →L[ℝ] H) {C : ℝ} (hL : ‖L‖ ≤ C) :
    IsBoundedMomentumFunction (fun p ↦ L (f p) (g p)) (2 * C * M * M') where
  periodic ℓ hℓ p := by simp only [hf.periodic ℓ hℓ p, hg.periodic ℓ hℓ p]
  differentiable p := (L.hasFDerivAt_of_bilinear (hf.differentiable p).hasFDerivAt
    (hg.differentiable p).hasFDerivAt).differentiableAt
  norm_le p := by
    have hC := (norm_nonneg L).trans hL
    have := mul_nonneg (mul_nonneg hC hf.nonneg) hg.nonneg
    calc ‖L (f p) (g p)‖ ≤ ‖L‖ * ‖f p‖ * ‖g p‖ := L.le_opNorm₂ _ _
      _ ≤ C * M * M' := mul_le_mul (mul_le_mul hL (hf.norm_le p) (norm_nonneg _) hC)
          (hg.norm_le p) (norm_nonneg _) (mul_nonneg hC hf.nonneg)
      _ ≤ 2 * C * M * M' := by linarith
  norm_fderiv_le p := by
    have hC := (norm_nonneg L).trans hL
    have h₁ : ‖L‖ * ‖f p‖ * ‖fderiv ℝ g p‖ ≤ C * M * M' :=
      mul_le_mul (mul_le_mul hL (hf.norm_le p) (norm_nonneg _) hC) (hg.norm_fderiv_le p)
        (norm_nonneg _) (mul_nonneg hC hf.nonneg)
    have h₂ : ‖L‖ * ‖fderiv ℝ f p‖ * ‖g p‖ ≤ C * M * M' :=
      mul_le_mul (mul_le_mul hL (hf.norm_fderiv_le p) (norm_nonneg _) hC) (hg.norm_le p)
        (norm_nonneg _) (mul_nonneg hC hf.nonneg)
    exact (norm_fderiv_bilinear_le L (hf.differentiable p) (hg.differentiable p)).trans
      ((add_le_add h₁ h₂).trans_eq (by ring))

theorem comp_neg (hf : IsBoundedMomentumFunction f M) :
    IsBoundedMomentumFunction (fun p ↦ f (-p)) M where
  periodic ℓ hℓ p := by
    beta_reduce
    rw [neg_add, hf.periodic _ (neg_mem hℓ)]
  differentiable := hf.differentiable.comp differentiable_id.neg
  norm_le p := hf.norm_le _
  norm_fderiv_le p := by
    have h := ((hf.differentiable (-p)).hasFDerivAt.comp p (hasFDerivAt_id p).neg).fderiv
    refine (congrArg Norm.norm h).trans_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hf.norm_fderiv_le (-p))))
    rw [norm_neg]
    exact ContinuousLinearMap.norm_id_le

end IsBoundedMomentumFunction

/-- The values of a bounded symbol at a field of norm at most `1` on the cell. -/
theorem IsBoundedFieldSymbol.isBoundedMomentumFunction {D Dz E E₁ V V₁ : Type*} [Fintype D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [AddCommGroup V₁] [Module ℂ V₁]
    {e : RealForm E V} {e₁ : RealForm E₁ V₁} {M : ℝ}
    {t : EuclideanSpace ℝ (Fin 4) → (Dz → V) →ₗ[ℂ] (D → V₁)} (h : IsBoundedFieldSymbol e e₁ t M)
    {u : Dz → V} (hu : ∀ d, ‖e.toWithInner (u d)‖ ≤ 1) :
    IsBoundedMomentumFunction (fun p d ↦ e₁.toWithInner (t p u d)) M :=
  ⟨fun ℓ hℓ p ↦ by simp only [h.periodic ℓ hℓ p], h.differentiable u, h.norm_le u hu,
    h.norm_fderiv_le u hu⟩

end CoreLean.WilsonLoop
