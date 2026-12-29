module

public import CoreLean.WilsonLoop.Core.OneLoopVertexFamilyInverse
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.PseudoInverse

/-!
# The first vertices of a pseudo-inverse have one-loop bounds

The gauge parameter `φ = (DᵀD)⁻¹Dᵀ = D⁺` of the covariant derivative is singular at small momenta,
of the degree `1`, while the projection `D D⁺` has the degree `0`.  If the covariant derivative
changes by `A(B)`, linear in the field and of the degree `0`, and `D` is injective, then to the
first order `D⁺` changes by `-D⁺ A D⁺ + D⁺ (D⁺)ᵀ Aᵀ (1 - D D⁺)`, of the degree `2`.  So the
derivative "raises the degree by at most one" (Supplement `S-prop:current-terms`(d)), and the
projection onto the gradients, whose derivative has the degree `1`, likewise.  The norm of `D`,
which grows with the inverse of the spacing, does not enter.

The same holds for a map `T` whose pseudo-inverse is bounded, with the degree `0` for all of them.
This is the case of `(D, P)`, `P` the average of the gauge parameters, with `(D, P)⁺ = G' (D, P)ᵀ`,
and of the map `T` with `TᵀT = Δ_𝖺`.

The vertices of first order only are needed, so the families here are the expansions to the first
order, `T⁺ + DT⁺[A(B)]` with the map `ContinuousLinearMap.pinvDeriv`.

This map is the derivative of the pseudo-inverse at an injective `T` only
(`ContinuousLinearMap.hasFDerivAt_pinv`), as for the covariant derivative on the cosets `𝒪 ≠ ℤp` of
the source.  On the whole torus the covariant derivative kills the constants at `U = 1`, and the
pseudo-inverse is not differentiable there.  The regularised pseudo-inverse is, and its derivative
has one more term (`ContinuousLinearMap.hasFDerivAt_regPinv`).  The theorems below bound the
explicit families for every `T`.

## Main statements

* `IsOneLoopVertexFamily.pinv_add_pinvDeriv`: the pseudo-inverse.
* `IsOneLoopVertexFamily.comp_pinv_add_compPinvDeriv`: the projection onto the range.

## References

* Supplement `S-prop:current-terms`(d) ("replacing `φ_A` by its derivative
  `(∂ᵀ∂)⁻¹[D₁ᵀ(1 - Π_D)A - ∂ᵀD₁φ_A]` ... raises the degree of its term by at most `1`").
-/

@[expose] public section

open Filter Representation AddAction ContinuousLinearMap

noncomputable section

namespace CoreLean.WilsonLoop.IsOneLoopVertexFamily

attribute [local instance] AddAction.prodSnd

variable {D D' E E₀ E₀' V₀ V₀' : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₀'] [Module ℂ V₀']
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Y Y' : α → Type*} [∀ a, Fintype (Y a)]
  [∀ a, Fintype (Y' a)] [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  {l : Filter α} {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' V₀'}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')}
  {T : ∀ a, Site (K a) → PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'} {v M₁ M₂ M : ℝ}

omit [FiniteDimensional ℝ E] [∀ a, AddAction (Site (K a)) (Y a)] in
/-- The projection onto the complement of the range. -/
private theorem id_sub_comp_pinv
    (hσ : ∀ a, (RealForm.piLp (fun _ : Y' a ↦ e₀') 2).IsComplexification (σ a)
      (translation ℂ V₀' (Site (K a)) (Y' a)))
    (hR : IsOneLoopVertexFamily (E := E) l c' c' e₀' e₀' σ σ (fun a q _ ↦ T a q ∘L (T a q).pinv)
      0 0 M₂) :
    IsOneLoopVertexFamily (E := E) l c' c' e₀' e₀' σ σ
      (fun a q _ ↦ .id ℝ _ - T a q ∘L (T a q).pinv) 0 0 (1 + M₂) :=
  (IsOneLoopVertexFamily.id hσ 0).sub hR

/-- **The pseudo-inverse to the first order in the field** (Supplement `S-prop:current-terms`(d)):
if `T⁺` has the degree `v` and `T T⁺` and the change `A(B)` of `T` have the degree `0`, then
`T⁺ + DT⁺[A(B)]`, `DT⁺ = pinvDeriv T`, has the degree `v` with the cost `v` of an insertion.  This
is the expansion of `(T + A(B))⁺` for an injective `T`; for the general case see
`ContinuousLinearMap.hasFDerivAt_regPinv`. -/
theorem pinv_add_pinvDeriv
    (hσ : ∀ a, (RealForm.piLp (fun _ : Y' a ↦ e₀') 2).IsComplexification (σ a)
      (translation ℂ V₀' (Site (K a)) (Y' a)))
    (hφ : IsOneLoopVertexFamily (E := E) l c' c e₀' e₀ σ ρ (fun a q _ ↦ (T a q).pinv) v 0 M₁)
    (hv : 0 ≤ v)
    (hR : IsOneLoopVertexFamily (E := E) l c' c' e₀' e₀' σ σ (fun a q _ ↦ T a q ∘L (T a q).pinv)
      0 0 M₂)
    (hA : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A 0 0 M)
    (h0 : ∀ᶠ a in l, ∀ q, A a q 0 = 0) :
    IsOneLoopVertexFamily l c' c e₀' e₀ σ ρ
      (fun a q B ↦ (T a q).pinv + pinvDeriv (T a q) (A a q B)) v v
      (M₁ + (36 * M₁ ^ 2 * M + 216 * M₁ ^ 2 * M * (1 + M₂))) := by
  have h₁ := (hφ.comp (hA.comp hφ le_rfl hv (zero_add v)) hv hv rfl).neg
  have h₂ := hφ.comp (hφ.adjoint.comp (hA.adjoint.comp (id_sub_comp_pinv hσ hR) le_rfl le_rfl
    (add_zero 0)) hv le_rfl (add_zero v)) hv hv rfl
  refine ((hφ.mono_degree hv).add (((h₁.add h₂).mono_of_apply_zero (w' := v) (κ' := v)
    (h0.mono fun a h0 q ↦ ?_) (by linarith) (by linarith)).congr fun a q B ↦ rfl)).mono
      (le_of_eq ?_)
  · simp only [h0, map_zero, zero_comp, comp_zero, neg_zero, add_zero]
  · ring

/-- **The projection onto the range to the first order in the field** (Supplement
`S-prop:current-terms`(d)): under the same hypotheses `T T⁺ + D(T T⁺)[A(B)]` has the degree `0`
with the cost `v` of an insertion. -/
theorem comp_pinv_add_compPinvDeriv
    (hσ : ∀ a, (RealForm.piLp (fun _ : Y' a ↦ e₀') 2).IsComplexification (σ a)
      (translation ℂ V₀' (Site (K a)) (Y' a)))
    (hφ : IsOneLoopVertexFamily (E := E) l c' c e₀' e₀ σ ρ (fun a q _ ↦ (T a q).pinv) v 0 M₁)
    (hv : 0 ≤ v)
    (hR : IsOneLoopVertexFamily (E := E) l c' c' e₀' e₀' σ σ (fun a q _ ↦ T a q ∘L (T a q).pinv)
      0 0 M₂)
    (hA : IsOneLoopVertexFamily l c c' e₀ e₀' ρ σ A 0 0 M)
    (h0 : ∀ᶠ a in l, ∀ q, A a q 0 = 0) :
    IsOneLoopVertexFamily l c' c' e₀' e₀' σ σ
      (fun a q B ↦ T a q ∘L (T a q).pinv + compPinvDeriv (T a q) (A a q B)) 0 v
      (M₂ + 72 * (1 + M₂) * M * M₁) := by
  have h := (id_sub_comp_pinv hσ hR).comp (hA.comp hφ le_rfl hv (zero_add v)) le_rfl hv (zero_add v)
  refine ((hR.mono_degree hv).add (((h.add h.adjoint).mono_of_apply_zero (w' := 0)
    (κ' := v) (h0.mono fun a h0 q ↦ ?_) (by linarith) (by linarith)).congr fun a q B ↦ rfl)).mono
      (le_of_eq ?_)
  · simp only [h0, map_zero, zero_comp, comp_zero, add_zero]
  · ring

end CoreLean.WilsonLoop.IsOneLoopVertexFamily
