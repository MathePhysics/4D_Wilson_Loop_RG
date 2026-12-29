module

public import CoreLean.WilsonLoop.Core.VertexFamilyGerm

/-!
# The inverse of an operator with a perturbation which vanishes at `0`

The forms of the levels are `A₀ + D(B)`, with `A₀` constant and `D(0) = 0`.  In the units in which
the inverse of `A₀` is bounded uniformly in the level, `A₀` itself is not.  So the rule for an
inverse (`IsOneLoopVertexFamily.ringInverse`), which asks for a bound of the whole operator, is
applied to `1 + A₀⁻¹ D(B)`, and `(A₀ + D(B))⁻¹ = (1 + A₀⁻¹ D(B))⁻¹ A₀⁻¹`.

## Main statements

* `IsOneLoopVertexFamily.id`: the identity.
* `IsOneLoopVertexFamily.ringInverse_of_const`: the rule for an inverse in terms of the families.
* `IsOneLoopVertexFamily.ringInverse_add`: the bounds of `(A₀ + D(B))⁻¹` from those of `A₀⁻¹` and
  of `D`.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:g-one-inverse`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

/-- The identity is a regular factor. -/
theorem isSingularFactor_cellL_id {D E V : Type*} [Fintype D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [AddCommGroup V]
    [Module ℂ V] (e : RealForm E V) : IsSingularFactor (ι := Fin 4) 0 1
      fun _ ↦ e.cellL e (LinearMap.id : (D → V) →ₗ[ℂ] D → V) := by
  refine IsRegularFactor.isSingularFactor
    ⟨fun _ _ _ ↦ rfl, fun _ ↦ differentiableAt_const _, fun _ ↦ ?_, fun q ↦ ?_⟩
  · rw [RealForm.cellL_id]
    exact ContinuousLinearMap.norm_id_le
  · rw [fderiv_const_apply, norm_zero]
    exact zero_le_one

namespace IsOneLoopVertexFamily

variable {D E E₀ V₀ : Type*} [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [AddCommGroup V₀] [Module ℂ V₀] {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y : α → Type*} [∀ a, Fintype (Y a)] [∀ a, AddAction (Site (K a)) (Y a)] {l : Filter α}
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)} {e₀ : RealForm E₀ V₀}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}

/-- **The identity** as a family with one-loop bounds. -/
theorem id (hρ : ∀ a, (RealForm.piLp (fun _ : Y a ↦ e₀) 2).IsComplexification (ρ a)
      (translation ℂ V₀ (Site (K a)) (Y a))) (κ : ℝ) :
    IsOneLoopVertexFamily (E := E) l c c e₀ e₀ ρ ρ
      (fun a _ _ ↦ (1 : PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y a ↦ E₀)) 0 κ 1 := by
  refine .const hρ hρ (C := fun _ _ ↦ 1) (fun a _ ↦ ⟨fun _ _ ↦ rfl⟩) (c₀ := fun _ ↦ LinearMap.id)
    ?_ (isSingularFactor_cellL_id e₀)
  refine (IsTorusSymbolAlong.const _ _).congr (fun a q' _ ↦ ?_) fun _ _ ↦ rfl
  have h : (RealForm.piLp (fun _ : Y a ↦ e₀) 2).extendHom (RealForm.piLp (fun _ : Y a ↦ e₀) 2)
      (1 : PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y a ↦ E₀).toLinearMap =
        LinearMap.id := by
    rw [RealForm.extendHom_self]
    exact RealForm.extend_id _
  rw [h, blochFibre_id]

variable [FiniteDimensional ℝ E]

/-- **The bounds of an inverse from those of the inverse at `0`** as a constant family
(`IsOneLoopVertexFamily.ringInverse`). -/
theorem ringInverse_of_const
    {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y a ↦ E₀} {v w κ κ' M M' : ℝ}
    (hA : IsOneLoopVertexFamily l c c e₀ e₀ ρ ρ A w κ M) (hu : ∀ᶠ a in l, ∀ q, IsUnit (A a q 0))
    (hG : IsOneLoopVertexFamily (E := E) l c c e₀ e₀ ρ ρ (fun a q _ ↦ Ring.inverse (A a q 0))
      v κ' M') (hv : 0 ≤ v) (hw : 0 ≤ w) :
    IsOneLoopVertexFamily l c c e₀ e₀ ρ ρ (fun a q b ↦ Ring.inverse (A a q b)) v (v + w + κ)
      (M' + 4 * M' ^ 2 * M + 16 * M' ^ 3 * M ^ 2) := by
  obtain ⟨s, hs, hsb⟩ := hG
  refine hA.ringInverse hu (hs.symbol_zero.congr (fun a q' q ↦ ?_) fun _ _ ↦ rfl)
    hsb.zero_order hv hw
  rw [RealForm.extendHom_self]

/-- **The bounds of `(A₀ + D(B))⁻¹`** for an invertible operator `A₀` and a family `D` which
vanishes at `0` on the large tori (Supplement `S-prop:current-terms`(d)), from those of `A₀⁻¹` and
of `D`; no bound of `A₀` itself is needed.  Every insertion costs `v + w + κ`, for the degree `v` of
`A₀⁻¹`. -/
theorem ringInverse_add
    {A₀ : ∀ a, Site (K a) → PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y a ↦ E₀}
    {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y a ↦ E₀} {v w κ M M' : ℝ}
    (hu : ∀ᶠ a in l, ∀ q, IsUnit (A₀ a q))
    (hG : IsOneLoopVertexFamily (E := E) l c c e₀ e₀ ρ ρ (fun a q _ ↦ Ring.inverse (A₀ a q))
      v κ M')
    (hA : IsOneLoopVertexFamily l c c e₀ e₀ ρ ρ A w κ M)
    (h0 : ∀ᶠ a in l, ∀ q, A a q 0 = 0) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    IsOneLoopVertexFamily l c c e₀ e₀ ρ ρ (fun a q b ↦ Ring.inverse (A₀ a q + A a q b))
      v (v + w + κ)
      (6 * (1 + 4 * (1 + 6 * M' * M) + 16 * (1 + 6 * M' * M) ^ 2) * M') := by
  have := e₀.finiteDimensional_complex
  have ⟨_, hs, _⟩ := hA
  have hρ := hs.isComplexification_left
  -- the bounds of `1 + A₀⁻¹ D(B)` and of its inverse
  have hX := (hG.comp hA hv hw rfl).of_apply_zero
    (h0.mono fun a h0 q ↦ by rw [h0, ContinuousLinearMap.comp_zero]) (add_nonneg hv hw)
  have hY := (IsOneLoopVertexFamily.id (E := E) (l := l) (c := c) hρ (v + w + κ)).add hX
  have h1 : ∀ᶠ a in l, ∀ q,
      (1 : PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] _) + Ring.inverse (A₀ a q) ∘L A a q 0 = 1 :=
    h0.mono fun a h0 q ↦ by rw [h0, ContinuousLinearMap.comp_zero, add_zero]
  have hi := hY.ringInverse (g₀ := fun _ ↦ LinearMap.id) (v := 0) (M' := 1)
    (h1.mono fun a h1 q ↦ by rw [h1]; exact isUnit_one) (by
      refine (IsTorusSymbolAlong.const _ _).congr' (h1.mono fun a h1 q' q ↦ ?_) fun _ _ ↦ rfl
      have h : (RealForm.piLp (fun _ : Y a ↦ e₀) 2).extend (Ring.inverse
          ((1 : PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] _) + Ring.inverse (A₀ a q) ∘L A a q 0)
            ).toLinearMap = LinearMap.id := by
        rw [h1, Ring.inverse_one]
        exact RealForm.extend_id _
      rw [h, blochFibre_id]) (isSingularFactor_cellL_id e₀) le_rfl le_rfl
  rw [zero_add, zero_add, one_pow, one_pow, mul_one, mul_one] at hi
  refine (hi.comp (hG.mono_degree (by linarith)) le_rfl hv (zero_add v)).congr_of_eventuallyEq
    (hu.mono fun a hu q ↦ .of_forall fun b ↦ ?_)
  have h : A₀ a q + A a q b = A₀ a q * (1 + Ring.inverse (A₀ a q) ∘L A a q b) := by
    rw [mul_add, mul_one]
    exact congrArg _ (Ring.mul_inverse_cancel_left _ _ (hu q)).symm
  beta_reduce
  rw [h, Ring.inverse_mul (.inl (hu q))]
  rfl

end IsOneLoopVertexFamily

end CoreLean.WilsonLoop
