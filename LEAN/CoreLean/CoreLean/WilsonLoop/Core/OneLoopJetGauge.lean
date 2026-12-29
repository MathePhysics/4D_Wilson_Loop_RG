module

public import CoreLean.WilsonLoop.Core.OneLoopJet
public import CoreLean.WilsonLoop.Core.UniformLandauGauge

/-!
# The gauge parameter to the first order in the background

Let `D` be the covariant derivative and `P` the average of the gauge parameters, both depending on
the background field, `Δ'_𝖺 = DᵀD + PᵀP` and `G' = Δ'_𝖺⁻¹`.  If the changes of `D` and `P` have the
degree `0`, then so have the operators `G'`, `D G'`, the gauge parameter `λ = G' R Dᵀ`, the operator
`D λ` and the change of `R Dᵀ`, to the first order in the field (Supplement
`S-prop:current-terms`(d)).  At the field `0` bounds of `G'`, `D G'`, `D G' Dᵀ` and a lower bound
of `P G'² Pᵀ` are used.  The constants depend on these only, not on the norm of `D`.

## Main definitions

* `IsOneLoopGaugeData`: the operators `D`, `P` with these bounds.

## Main statements

* `IsOneLoopGaugeData.gaugeParameter_jet`, `.gradient_comp_gaugeParameter_jet`,
  `.landauProjection_comp_adjoint_sub_jet`.

## References

* Supplement `S-prop:current-terms`(d); Core `def:landau-operators`(i).
-/

@[expose] public section

open Filter Representation AddAction ContinuousLinearMap

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology InnerProductSpace Topology

attribute [local instance] AddAction.prodSnd

variable {D₀ D₁ D₂ E E₀ V₀ : Type*} [Fintype D₀] [Fintype D₁] [Fintype D₂]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [AddCommGroup V₀] [Module ℂ V₀] {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y₀ Y₁ Y₂ : α → Type*} [∀ a, Fintype (Y₀ a)] [∀ a, Fintype (Y₁ a)] [∀ a, Fintype (Y₂ a)]
  [∀ a, AddAction (Site (K a)) (Y₀ a)] [∀ a, AddAction (Site (K a)) (Y₁ a)]
  [∀ a, AddAction (Site (K a)) (Y₂ a)]

/-- **A covariant derivative `D` and an average `P` with uniform bounds to the first order in the
field** (Supplement `S-prop:current-terms`(d)).  The norm of `D` itself is not bounded.  Every
condition is one on the large tori. -/
structure IsOneLoopGaugeData (l : Filter α)
    (c₀ : ∀ a, FundamentalChart (Site (K a)) D₀ (Y₀ a))
    (c₁ : ∀ a, FundamentalChart (Site (K a)) D₁ (Y₁ a))
    (c₂ : ∀ a, FundamentalChart (Site (K a)) D₂ (Y₂ a)) (e₀ : RealForm E₀ V₀)
    (ρ₀ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₀ a ↦ E₀))
    (ρ₁ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₁ a ↦ E₀))
    (ρ₂ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₂ a ↦ E₀))
    (D : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y₀ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₁ a ↦ E₀)
    (P : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y₀ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₂ a ↦ E₀) (γ M : ℝ) : Prop where
  pos : 0 < γ
  isUnit : ∀ᶠ a in l, ∀ q, IsUnit (constraintLaplacianL (D a q 0) (P a q 0) 1)
  /-- `P G'² Pᵀ` is bounded below. -/
  averageInverseSq_ge : ∀ᶠ a in l, ∀ q f, γ * ‖f‖ ^ 2 ≤
    ⟪f, averageInverseSqL (constraintLaplacianL (D a q 0) (P a q 0) 1) (P a q 0) f⟫_ℝ
  gradient_sub : IsOneLoopJet l c₀ c₁ e₀ e₀ ρ₀ ρ₁ (fun a q B ↦ D a q B - D a q 0) 0 0 M
  gaugeAverage : IsOneLoopJet l c₀ c₂ e₀ e₀ ρ₀ ρ₂ P 0 0 M
  /-- `G'`. -/
  propagator : IsOneLoopVertexFamily (E := E) l c₀ c₀ e₀ e₀ ρ₀ ρ₀
    (fun a q _ ↦ Ring.inverse (constraintLaplacianL (D a q 0) (P a q 0) 1)) 0 0 M
  /-- `D G'`. -/
  gradient_comp_propagator : IsOneLoopVertexFamily (E := E) l c₀ c₁ e₀ e₀ ρ₀ ρ₁
    (fun a q _ ↦ D a q 0 ∘L Ring.inverse (constraintLaplacianL (D a q 0) (P a q 0) 1)) 0 0 M
  /-- `D G' Dᵀ`. -/
  gradient_comp_propagator_comp_adjoint : IsOneLoopVertexFamily (E := E) l c₁ c₁ e₀ e₀ ρ₁ ρ₁
    (fun a q _ ↦ D a q 0 ∘L Ring.inverse (constraintLaplacianL (D a q 0) (P a q 0) 1) ∘L
      adjoint (D a q 0)) 0 0 M

private theorem adjoint_ringInverse_constraintLaplacianL {X Y Z : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    (D : Y →L[ℝ] X) (P : Y →L[ℝ] Z) (a : ℝ) :
    adjoint (Ring.inverse (constraintLaplacianL D P a)) =
      Ring.inverse (constraintLaplacianL D P a) := by
  rw [← star_eq_adjoint, ← Ring.inverse_star]
  simp [constraintLaplacianL, star_eq_adjoint, adjoint_comp]

/-- The constant of `S N⁻¹ Rᵀ` for a sum `N` of two squares: `K` bounds the products at the field
`0`, and `M` the changes. -/
def propagatorJetConst (K M : ℝ) : ℝ :=
  K + (6 * M * K + 6 * K * M + (72 * K ^ 2 * M + 72 * K ^ 2 * M))

/-- The constant of `G'` and of its products with `D` and `Dᵀ`. -/
def gaugePropagatorConst (M : ℝ) : ℝ := propagatorJetConst (M + 6 * M * M) (M + M)

/-- The constant of `(P G'² Pᵀ)⁻¹`. -/
def averageInverseSqConst (γ M : ℝ) : ℝ :=
  let m := 6 * (6 * M * gaugePropagatorConst M) * (6 * gaugePropagatorConst M * M)
  coerciveInverseJetConst γ m

/-- The constant of `(1 - R) Dᵀ`. -/
def gaugeReductionJetConst (γ M : ℝ) : ℝ :=
  6 * (6 * gaugePropagatorConst M * M) *
    (6 * averageInverseSqConst γ M * (6 * M * gaugePropagatorConst M))

namespace IsOneLoopGaugeData

variable {l : Filter α} {c₀ : ∀ a, FundamentalChart (Site (K a)) D₀ (Y₀ a)}
  {c₁ : ∀ a, FundamentalChart (Site (K a)) D₁ (Y₁ a)}
  {c₂ : ∀ a, FundamentalChart (Site (K a)) D₂ (Y₂ a)} {e₀ : RealForm E₀ V₀}
  {ρ₀ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₀ a ↦ E₀)}
  {ρ₁ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₁ a ↦ E₀)}
  {ρ₂ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y₂ a ↦ E₀)}
  {D : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y₀ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₁ a ↦ E₀}
  {P : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y₀ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y₂ a ↦ E₀} {γ M : ℝ}
  (h : IsOneLoopGaugeData l c₀ c₁ c₂ e₀ ρ₀ ρ₁ ρ₂ D P γ M)
include h

/-- The constant is nonnegative. -/
theorem nonneg : 0 ≤ M := h.propagator.nonneg

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- `Δ'_𝖺` is differentiable at the field `0`. -/
theorem eventually_differentiableAt_constraintLaplacian : ∀ᶠ a in l, ∀ q,
    DifferentiableAt ℝ (fun B ↦ constraintLaplacianL (D a q B) (P a q B) 1) 0 := by
  filter_upwards [h.gradient_sub.eventually_differentiableAt,
    h.gaugeAverage.eventually_differentiableAt] with a hD hP q
  exact (show DifferentiableAt ℝ (D a q) 0 by
    simpa using (hD q).add_const (D a q 0)).adjoint_comp_self.add
      ((hP q).adjoint_comp_self.const_smul ((1 : ℝ) : ℝ))

/-- The operators `S G' Rᵀ`, for `S` and `R` whose changes have the degree `0`. -/
private theorem comp_propagator_comp_adjoint {D' D'' : Type*} [Fintype D'] [Fintype D'']
    {Y' Y'' : α → Type*} [∀ a, Fintype (Y' a)] [∀ a, Fintype (Y'' a)]
    [∀ a, AddAction (Site (K a)) (Y' a)] [∀ a, AddAction (Site (K a)) (Y'' a)]
    {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
    {c'' : ∀ a, FundamentalChart (Site (K a)) D'' (Y'' a)}
    {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀)}
    {τ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y'' a ↦ E₀)}
    {S : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y₀ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀}
    {R : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y₀ a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y'' a ↦ E₀}
    (hS : IsOneLoopJet l c₀ c' e₀ e₀ ρ₀ σ (fun a q B ↦ S a q B - S a q 0) 0 0
      (M + M))
    (hR : IsOneLoopJet l c₀ c'' e₀ e₀ ρ₀ τ (fun a q B ↦ R a q B - R a q 0) 0 0
      (M + M))
    (hW : IsOneLoopVertexFamily (E := E) l c'' c' e₀ e₀ τ σ (fun a q _ ↦ S a q 0 ∘L
      Ring.inverse (constraintLaplacianL (D a q 0) (P a q 0) 1) ∘L adjoint (R a q 0)) 0 0 M)
    (hX : IsOneLoopVertexFamily (E := E) l c₀ c' e₀ e₀ ρ₀ σ (fun a q _ ↦ S a q 0 ∘L
      Ring.inverse (constraintLaplacianL (D a q 0) (P a q 0) 1)) 0 0 M)
    (hZ : IsOneLoopVertexFamily (E := E) l c₀ c'' e₀ e₀ ρ₀ τ (fun a q _ ↦ R a q 0 ∘L
      Ring.inverse (constraintLaplacianL (D a q 0) (P a q 0) 1)) 0 0 M)
    (hXD : IsOneLoopVertexFamily (E := E) l c₁ c' e₀ e₀ ρ₁ σ (fun a q _ ↦ (S a q 0 ∘L
      Ring.inverse (constraintLaplacianL (D a q 0) (P a q 0) 1)) ∘L adjoint (D a q 0)) 0 0 M)
    (hZD : IsOneLoopVertexFamily (E := E) l c₁ c'' e₀ e₀ ρ₁ τ (fun a q _ ↦ (R a q 0 ∘L
      Ring.inverse (constraintLaplacianL (D a q 0) (P a q 0) 1)) ∘L adjoint (D a q 0)) 0 0 M) :
    IsOneLoopJet l c'' c' e₀ e₀ τ σ (fun a q B ↦ S a q B ∘L
      Ring.inverse (constraintLaplacianL (D a q B) (P a q B) 1) ∘L adjoint (R a q B)) 0 0
      (propagatorJetConst (M + 6 * M * M) (M + M)) := by
  have hM := h.nonneg
  have hK : M ≤ M + 6 * M * M := by nlinarith [mul_nonneg hM hM]
  have hP0 := h.gaugeAverage.apply_zero
  have hK' : 6 * M * M ≤ M + 6 * M * M := by linarith
  have hN₁ := IsOneLoopJet.comp_square_sub (w := 0) (hX.mono hK) (hZ.mono hK) (hXD.mono hK)
    (hZD.mono hK) (h.gradient_sub.mono (by linarith : M ≤ M + M)) le_rfl le_rfl le_rfl le_rfl
    (by simp) (by simp)
  have hN₂ := IsOneLoopJet.comp_square_sub (w := 0) (hX.mono hK) (hZ.mono hK)
    ((hX.comp hP0.adjoint le_rfl le_rfl (add_zero 0)).mono hK')
    ((hZ.comp hP0.adjoint le_rfl le_rfl (add_zero 0)).mono hK') h.gaugeAverage.sub_apply_zero
    le_rfl le_rfl le_rfl le_rfl (by simp) (by simp)
  refine IsOneLoopJet.comp_ringInverse_comp_adjoint (x := 0) (z := 0) (u := 0)
    (N := fun a q B ↦ constraintLaplacianL (D a q B) (P a q B) 1) (.of_forall fun a q ↦ ?_)
    h.isUnit ?_ (hW.mono hK) (hX.mono hK) (hZ.mono hK) hS hR
    ((hN₁.add hN₂).congr fun a q B ↦ ?_) le_rfl le_rfl le_rfl (by simp) (by simp) (by simp)
  · simp [constraintLaplacianL, adjoint_comp]
  · exact h.eventually_differentiableAt_constraintLaplacian
  · simp only [constraintLaplacianL, RCLike.ofReal_one, one_smul, comp_add, add_comp, comp_sub,
      sub_comp]
    abel

omit [FiniteDimensional ℝ E] in
/-- The identity does not change. -/
private theorem id_sub_id : IsOneLoopJet (E := E) l c₀ c₀ e₀ e₀ ρ₀ ρ₀
    (fun _ _ _ ↦ .id ℝ _ - .id ℝ _) 0 0 (M + M) :=
  h.propagator.isOneLoopJet.sub_apply_zero.congr fun _ _ _ ↦ by simp

omit [FiniteDimensional ℝ E] in
private theorem gradient_sub' :
    IsOneLoopJet l c₀ c₁ e₀ e₀ ρ₀ ρ₁ (fun a q B ↦ D a q B - D a q 0) 0 0 (M + M) :=
  h.gradient_sub.mono (by linarith [h.nonneg])

/-- `G' Dᵀ` at the field `0`. -/
private theorem propagator_comp_adjoint_zero : IsOneLoopVertexFamily (E := E) l c₁ c₀ e₀ e₀ ρ₁ ρ₀
    (fun a q _ ↦ Ring.inverse (constraintLaplacianL (D a q 0) (P a q 0) 1) ∘L adjoint (D a q 0))
      0 0 M :=
  h.gradient_comp_propagator.adjoint.congr fun a q _ ↦ by
    rw [adjoint_comp, adjoint_ringInverse_constraintLaplacianL]

/-- **`G' = Δ'_𝖺⁻¹` to the first order.** -/
theorem propagator_jet : IsOneLoopJet l c₀ c₀ e₀ e₀ ρ₀ ρ₀
    (fun a q B ↦ Ring.inverse (constraintLaplacianL (D a q B) (P a q B) 1)) 0 0
      (gaugePropagatorConst M) :=
  (h.comp_propagator_comp_adjoint (S := fun _ _ _ ↦ .id ℝ _) (R := fun _ _ _ ↦ .id ℝ _)
    h.id_sub_id h.id_sub_id (by simpa [ContinuousLinearMap.adjoint_id] using h.propagator)
    (by simpa using h.propagator) (by simpa using h.propagator)
    (by simpa using h.propagator_comp_adjoint_zero)
    (by simpa using h.propagator_comp_adjoint_zero)).congr fun _ _ _ ↦ by
      simp [ContinuousLinearMap.adjoint_id]

/-- **`D G'` to the first order.** -/
theorem gradient_comp_propagator_jet : IsOneLoopJet l c₀ c₁ e₀ e₀ ρ₀ ρ₁
    (fun a q B ↦ D a q B ∘L Ring.inverse (constraintLaplacianL (D a q B) (P a q B) 1)) 0 0
      (gaugePropagatorConst M) :=
  (h.comp_propagator_comp_adjoint (S := D) (R := fun _ _ _ ↦ .id ℝ _)
    h.gradient_sub' h.id_sub_id
    (by simpa [ContinuousLinearMap.adjoint_id] using h.gradient_comp_propagator)
    h.gradient_comp_propagator (by simpa using h.propagator)
    h.gradient_comp_propagator_comp_adjoint
    (by simpa using h.propagator_comp_adjoint_zero)).congr fun _ _ _ ↦ by
      simp [ContinuousLinearMap.adjoint_id]

/-- **`G' Dᵀ` to the first order.** -/
theorem propagator_comp_adjoint_jet : IsOneLoopJet l c₁ c₀ e₀ e₀ ρ₁ ρ₀
    (fun a q B ↦ Ring.inverse (constraintLaplacianL (D a q B) (P a q B) 1) ∘L adjoint (D a q B))
      0 0 (gaugePropagatorConst M) :=
  (h.comp_propagator_comp_adjoint (S := fun _ _ _ ↦ .id ℝ _) (R := D)
    h.id_sub_id h.gradient_sub' (by simpa using h.propagator_comp_adjoint_zero)
    (by simpa using h.propagator) h.gradient_comp_propagator
    (by simpa using h.propagator_comp_adjoint_zero)
    h.gradient_comp_propagator_comp_adjoint).congr fun _ _ _ ↦ by simp

/-- **`D G' Dᵀ` to the first order.** -/
theorem gradient_comp_propagator_comp_adjoint_jet : IsOneLoopJet l c₁ c₁ e₀ e₀ ρ₁ ρ₁
    (fun a q B ↦ D a q B ∘L Ring.inverse (constraintLaplacianL (D a q B) (P a q B) 1) ∘L
      adjoint (D a q B)) 0 0 (gaugePropagatorConst M) :=
  h.comp_propagator_comp_adjoint h.gradient_sub' h.gradient_sub'
    h.gradient_comp_propagator_comp_adjoint h.gradient_comp_propagator h.gradient_comp_propagator
    h.gradient_comp_propagator_comp_adjoint h.gradient_comp_propagator_comp_adjoint

/-- **`P G'² Pᵀ` to the first order.** -/
theorem averageInverseSq_jet : IsOneLoopJet l c₂ c₂ e₀ e₀ ρ₂ ρ₂
    (fun a q B ↦ averageInverseSqL (constraintLaplacianL (D a q B) (P a q B) 1) (P a q B)) 0 0
      (6 * (6 * M * gaugePropagatorConst M) * (6 * gaugePropagatorConst M * M)) :=
  ((h.gaugeAverage.comp h.propagator_jet le_rfl le_rfl (add_zero 0)).comp
    (h.propagator_jet.comp h.gaugeAverage.adjoint le_rfl le_rfl (add_zero 0)) le_rfl le_rfl
      (add_zero 0)).congr fun _ _ _ ↦ by rw [averageInverseSqL, comp_assoc]

/-- **Near the field `0` the operators `Δ'_𝖺` and `P G'² Pᵀ` are invertible.** -/
theorem eventually_isUnit : ∀ᶠ a in l, ∀ q, ∀ᶠ B in 𝓝 0,
    IsUnit (constraintLaplacianL (D a q B) (P a q B) 1) ∧
      IsUnit (averageInverseSqL (constraintLaplacianL (D a q B) (P a q B) 1) (P a q B)) := by
  filter_upwards [h.eventually_differentiableAt_constraintLaplacian,
    h.averageInverseSq_jet.eventually_differentiableAt, h.isUnit, h.averageInverseSq_ge]
    with a h₁ h₂ hu hc q
  exact ((h₁ q).continuousAt.eventually_mem (Units.isOpen.mem_nhds (hu q))).and
    ((h₂ q).continuousAt.eventually_mem (Units.isOpen.mem_nhds
      (ContinuousLinearMap.isUnit_of_forall_mul_sq_le_re_inner (𝕜 := ℝ) h.pos (hc q))))

variable [l.NeBot] (hK : Tendsto K l atTop)
include hK

/-- **`(P G'² Pᵀ)⁻¹` to the first order.** -/
theorem ringInverse_averageInverseSq_jet : IsOneLoopJet l c₂ c₂ e₀ e₀ ρ₂ ρ₂
    (fun a q B ↦ Ring.inverse (averageInverseSqL
      (constraintLaplacianL (D a q B) (P a q B) 1) (P a q B))) 0 0 (averageInverseSqConst γ M) :=
  h.averageInverseSq_jet.ringInverse_of_coercive hK h.pos h.averageInverseSq_ge

/-- The part `(1 - R) Dᵀ = G' Pᵀ (P G'² Pᵀ)⁻¹ P G' Dᵀ` removed by the projection `R`.  In terms of
pseudo-inverses this is the identity of `landauDivergence`, from which
`HasFDerivBound.landauDivergence` bounds the norm of the derivative of `R Dᵀ` at one momentum. -/
private theorem reduction_jet : IsOneLoopJet l c₁ c₀ e₀ e₀ ρ₁ ρ₀
    (fun a q B ↦ adjoint (D a q B) - landauProjectionL (D a q B) (P a q B) 1 ∘L adjoint (D a q B))
      0 0 (gaugeReductionJetConst γ M) :=
  ((h.propagator_jet.comp h.gaugeAverage.adjoint le_rfl le_rfl (add_zero 0)).comp
    ((h.ringInverse_averageInverseSq_jet hK).comp
      (h.gaugeAverage.comp h.propagator_comp_adjoint_jet le_rfl le_rfl (add_zero 0)) le_rfl le_rfl
        (add_zero 0)) le_rfl le_rfl (add_zero 0)).congr fun _ _ _ ↦ by
          simp [landauProjectionL, sub_comp, comp_assoc]

/-- **The change of `R Dᵀ` to the first order.** -/
theorem landauProjection_comp_adjoint_sub_jet : IsOneLoopJet l c₁ c₀ e₀ e₀ ρ₁ ρ₀
    (fun a q B ↦ landauProjectionL (D a q B) (P a q B) 1 ∘L adjoint (D a q B) -
      landauProjectionL (D a q 0) (P a q 0) 1 ∘L adjoint (D a q 0)) 0 0
        (M + (gaugeReductionJetConst γ M + gaugeReductionJetConst γ M)) :=
  (h.gradient_sub.adjoint.sub (h.reduction_jet hK).sub_apply_zero).congr fun _ _ _ ↦ by
    rw [map_sub]
    abel

/-- **The gauge parameter `λ = G' R Dᵀ` to the first order** (Core `def:landau-operators`(i)). -/
theorem gaugeParameter_jet : IsOneLoopJet l c₁ c₀ e₀ e₀ ρ₁ ρ₀
    (fun a q B ↦ landauGaugeParameterL (D a q B) (P a q B) 1) 0 0
      (gaugePropagatorConst M + 6 * gaugePropagatorConst M * gaugeReductionJetConst γ M) :=
  (h.propagator_comp_adjoint_jet.sub
    (h.propagator_jet.comp (h.reduction_jet hK) le_rfl le_rfl (add_zero 0))).congr fun _ _ _ ↦ by
      rw [landauGaugeParameterL, comp_sub]
      abel

/-- **`D λ` to the first order.** -/
theorem gradient_comp_gaugeParameter_jet : IsOneLoopJet l c₁ c₁ e₀ e₀ ρ₁ ρ₁
    (fun a q B ↦ D a q B ∘L landauGaugeParameterL (D a q B) (P a q B) 1) 0 0
      (gaugePropagatorConst M + 6 * gaugePropagatorConst M * gaugeReductionJetConst γ M) :=
  (h.gradient_comp_propagator_comp_adjoint_jet.sub (h.gradient_comp_propagator_jet.comp
    (h.reduction_jet hK) le_rfl le_rfl (add_zero 0))).congr fun _ _ _ ↦ by
      rw [landauGaugeParameterL, comp_sub, comp_assoc]
      abel

end IsOneLoopGaugeData

end CoreLean.WilsonLoop
