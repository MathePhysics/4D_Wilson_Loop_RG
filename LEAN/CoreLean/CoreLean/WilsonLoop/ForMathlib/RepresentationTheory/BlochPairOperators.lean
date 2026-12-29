module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochOneLoop

/-!
# The traces on a character of operators restricted to its block

## Main statements

* `Representation.fibreTrace_comp_realBlochProj`: the trace on the character `χ` does not see the
  projection onto the block of the pair of cosets of `χ`.
* `Representation.fibreOneLoopForm_apply_of_comp`: the one-loop form where the vertices are given
  operators after an operator `Q` which the trace on the character does not see.
* `Representation.fibreOneLoopForm_apply_of_eq`: the case `Q = 1`.
-/

@[expose] public section

open Finset

namespace Representation

variable {H V W : Type*} [AddCommGroup H] [Fintype H] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ρ : Representation ℝ (Multiplicative H) V} {σ : Representation ℂ (Multiplicative H) W}
  {e : RealForm V W} {ψ : AddChar H ℂ}

/-- The trace of a character does not see the projection onto its block. -/
theorem fibreTrace_comp_realBlochProj (hρσ : e.IsComplexification ρ σ) (χ : AddChar H ℂ)
    (f : Module.End ℝ V) :
    σ.fibreTrace e χ (f ∘ₗ ρ.realBlochProj ψ (ψ.blochPair χ)) = σ.fibreTrace e χ f := by
  classical
  have hP : e.extend (ρ.realBlochProj ψ (ψ.blochPair χ)) ∘ₗ σ.isotypicProj χ =
      σ.isotypicProj χ := by
    rw [realBlochProj, extend_realIsotypicProj hρσ (by simp [AddChar.blochPair_neg])]
    ext w
    rw [LinearMap.comp_apply, LinearMap.sum_apply,
      Finset.sum_eq_single_of_mem χ (by simp) fun χ' _ h ↦ ?_]
    · exact LinearMap.congr_fun (σ.orthogonalIdempotents_isotypicProj.idem χ) w
    · exact LinearMap.congr_fun (σ.orthogonalIdempotents_isotypicProj.ortho h) w
  rw [fibreTrace_apply, fibreTrace_apply, RealForm.extend_comp, ← LinearMap.comp_assoc,
    LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, hP, LinearMap.trace_comp_comm']

section OneLoopForm

variable {H V W X : Type*} [AddCommGroup H] [Fintype H] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {σ : Representation ℂ (Multiplicative H) W} {e : RealForm V W} {χ : AddChar H ℂ} {b : V →L[ℝ] V}
  {A₁ : X →L[ℝ] V →L[ℝ] V} {A₂ : X →L[ℝ] X →L[ℝ] V →L[ℝ] V} {x y : X} {M₁ M₁' M₂ : Module.End ℝ V}

/-- **The value of a one-loop form at two backgrounds** (`fibreOneLoopForm_apply`), where the
vertices are operators `M₁`, `M₁'`, `M₂` after an operator `Q`: if the trace on the character `χ`
does not see `Q`, and `Q` fixes the range of `b M₁' Q`, then `Q` drops out. The projection onto the
block of `χ` is such an operator (`fibreTrace_comp_realBlochProj`). -/
theorem fibreOneLoopForm_apply_of_comp {Q : Module.End ℝ V}
    (hQ : ∀ f : Module.End ℝ V, σ.fibreTrace e χ (f ∘ₗ Q) = σ.fibreTrace e χ f)
    (hb : Q ∘ₗ (b : V →ₗ[ℝ] V) ∘ₗ M₁' ∘ₗ Q = (b : V →ₗ[ℝ] V) ∘ₗ M₁' ∘ₗ Q)
    (h₁ : A₁ x = LinearMap.toContinuousLinearMap (M₁ ∘ₗ Q))
    (h₁' : A₁ y = LinearMap.toContinuousLinearMap (M₁' ∘ₗ Q))
    (h₂ : A₂ x y = LinearMap.toContinuousLinearMap (M₂ ∘ₗ Q)) :
    fibreOneLoopForm σ e χ b A₁ A₂ x y =
      σ.fibreTrace e χ (b ∘ₗ M₂) - σ.fibreTrace e χ (b ∘ₗ M₁ ∘ₗ b ∘ₗ M₁') := by
  have e₂ : ((b * LinearMap.toContinuousLinearMap (M₂ ∘ₗ Q) : V →L[ℝ] V) : V →ₗ[ℝ] V) =
      ((b : V →ₗ[ℝ] V) ∘ₗ M₂) ∘ₗ Q :=
    rfl
  have e₁ : ((b * LinearMap.toContinuousLinearMap (M₁ ∘ₗ Q) * b *
      LinearMap.toContinuousLinearMap (M₁' ∘ₗ Q) : V →L[ℝ] V) : V →ₗ[ℝ] V) =
        ((b : V →ₗ[ℝ] V) ∘ₗ M₁ ∘ₗ b ∘ₗ M₁') ∘ₗ Q :=
    congrArg (fun f ↦ (b : V →ₗ[ℝ] V) ∘ₗ M₁ ∘ₗ f) hb
  rw [fibreOneLoopForm_apply, h₁, h₁', h₂, e₂, e₁, hQ, hQ]

/-- `fibreOneLoopForm_apply_of_comp` for `Q = 1`: the one-loop form where the vertices are the
operators `M₁`, `M₁'`, `M₂`. -/
theorem fibreOneLoopForm_apply_of_eq (h₁ : A₁ x = LinearMap.toContinuousLinearMap M₁)
    (h₁' : A₁ y = LinearMap.toContinuousLinearMap M₁')
    (h₂ : A₂ x y = LinearMap.toContinuousLinearMap M₂) :
    fibreOneLoopForm σ e χ b A₁ A₂ x y =
      σ.fibreTrace e χ (b ∘ₗ M₂) - σ.fibreTrace e χ (b ∘ₗ M₁ ∘ₗ b ∘ₗ M₁') :=
  fibreOneLoopForm_apply_of_comp (Q := LinearMap.id) (fun _ ↦ rfl) rfl h₁ h₁' h₂

end OneLoopForm

end Representation
