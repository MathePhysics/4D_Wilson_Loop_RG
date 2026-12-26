module

public import CoreLean.WilsonLoop.Core.OneLoopMixedJetZero
public import CoreLean.WilsonLoop.Core.OneLoopVertexFamilyInverse

/-!
# The mixed jet of a perturbed propagator

The operator to invert in the current term is `T(x) + W(x, y)`, where `T(x) = Δ_𝖺(U(x))` has a
regular propagator `T(x)⁻¹` and `W` vanishes at `(0, 0)` (Supplement `S-eq:g-one-inverse`,
`S-prop:current-terms`(d)).  Neither `T` nor its derivatives are bounded, but
`(T + W)⁻¹ = (1 + T⁻¹ W)⁻¹ T⁻¹` has a one-loop mixed jet as soon as `T⁻¹` and `W` have one.

## Main statements

* `IsOneLoopMixedJet.ringInverse_add_of_apply_zero`: the inverse of `T + W`.
* `IsOneLoopMixedJet.ringInverse_comp_comp_adjoint_of_coercive`: the inverse of `Q X Qᵀ`, for a
  family `X` for which it is coercive at `(0, 0)`.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:g-one-inverse`.
-/

@[expose] public section

open Filter Representation AddAction

/-- `(t + w)⁻¹ = (1 + t⁻¹ w)⁻¹ t⁻¹` for an invertible `t`. -/
theorem Ring.inverse_add_eq_mul {R : Type*} [Ring R] {t : R} (ht : IsUnit t) (w : R) :
    Ring.inverse (t + w) = Ring.inverse (1 + Ring.inverse t * w) * Ring.inverse t := by
  obtain ⟨u, rfl⟩ := ht
  have h : (u : R) + w = u * (1 + Ring.inverse (u : R) * w) := by
    rw [mul_add, mul_one, Ring.inverse_unit, Units.mul_inv_cancel_left]
  rw [h]
  by_cases hv : IsUnit (1 + Ring.inverse (u : R) * w)
  · obtain ⟨v, hv⟩ := hv
    rw [← hv, ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev,
      Units.val_mul]
  · rw [Ring.inverse_non_unit _ hv, zero_mul,
      Ring.inverse_non_unit _ fun h ↦ hv ((u.isUnit_units_mul _).1 h)]

noncomputable section

namespace CoreLean.WilsonLoop.IsOneLoopMixedJet

open scoped LinearMap.ModuleTopology InnerProductSpace Topology

attribute [local instance] AddAction.prodSnd

variable {D D' E E₀ E₀' V₀ V₀' : Type*} [Fintype D] [Fintype D']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₀'] [Module ℂ V₀']
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' : α → Type*} [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)]
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  {l : Filter α} [l.NeBot] {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' V₀'}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')}
  {κ M M' : ℝ}

/-- **The mixed jet of the inverse of `T + W`**, for a family `T` with the inverses `G` and a
perturbation `W` which vanishes at `(0, 0)`. -/
theorem ringInverse_add_of_apply_zero (hK : Tendsto K l atTop)
    {T W : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y a ↦ E₀}
    (hρ : ∀ a, (RealForm.piLp (fun _ : Y a ↦ e₀) 2).IsComplexification (ρ a)
      (translation ℂ V₀ (Site (K a)) (Y a)))
    (hT : ∀ᶠ a in l, ∀ q, ∀ᶠ p in 𝓝 0, IsUnit (T a q p))
    (hG : IsOneLoopMixedJet l c c e₀ e₀ ρ ρ (fun a q p ↦ Ring.inverse (T a q p)) 0 κ M)
    (hW : IsOneLoopMixedJet l c c e₀ e₀ ρ ρ W 0 κ M') (hW0 : ∀ᶠ a in l, ∀ q, W a q 0 = 0) :
    IsOneLoopMixedJet l c c e₀ e₀ ρ ρ (fun a q p ↦ Ring.inverse (T a q p + W a q p)) 0 κ
      (6 * coerciveInverseJetConst 1 (1 + 6 * M * M') * M) := by
  have h1 := (IsOneLoopVertexFamily.id (l := l) (c := c) (e₀ := e₀) (E := E) hρ
    κ).isOneLoopMixedJet_snd
  have hX := h1.add (hG.comp hW le_rfl le_rfl (add_zero 0))
  have hI := hX.ringInverse_of_coercive hK one_pos (hW0.mono fun a ha q f ↦ by
    simp [ha q])
  refine (hI.comp hG le_rfl le_rfl (add_zero 0)).congr_of_eventuallyEq
    (hT.mono fun a ha q ↦ (ha q).mono fun p hp ↦ ?_)
  exact Ring.inverse_add_eq_mul hp _

/-- **The mixed jet of the inverse of `Q X Qᵀ`**, coercive at `(0, 0)`. -/
theorem ringInverse_comp_comp_adjoint_of_coercive (hK : Tendsto K l atTop)
    {X : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y a ↦ E₀}
    {Q : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'} {γ : ℝ}
    (hX : IsOneLoopMixedJet l c c e₀ e₀ ρ ρ X 0 κ M)
    (hQ : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ Q 0 κ M') (hγ : 0 < γ)
    (hc : ∀ᶠ a in l, ∀ q f, γ * ‖f‖ ^ 2 ≤
      ⟪f, (Q a q 0 ∘L X a q 0 ∘L ContinuousLinearMap.adjoint (Q a q 0)) f⟫_ℝ) :
    IsOneLoopMixedJet l c' c' e₀' e₀' σ σ (fun a q p ↦ Ring.inverse
      (Q a q p ∘L X a q p ∘L ContinuousLinearMap.adjoint (Q a q p))) 0 κ
        (coerciveInverseJetConst γ (6 * M' * (6 * M * M'))) :=
  (hQ.comp (hX.comp hQ.adjoint le_rfl le_rfl (add_zero 0)) le_rfl le_rfl
    (add_zero 0)).ringInverse_of_coercive hK hγ hc

end CoreLean.WilsonLoop.IsOneLoopMixedJet
