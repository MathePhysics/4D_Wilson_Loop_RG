module

public import CoreLean.WilsonLoop.Core.OneLoopMixedJet

/-!
# Mixed jets of families of operators which vanish at `0`

Only the vertices of a family `F(x, y)` of operators with `F(0, 0) = 0` matter, and then the degree
at `0` and the cost of an insertion may be exchanged, as for the vertex families
(`IsOneLoopVertexFamily.mono_of_apply_zero`).  In the composites with such a family the degree at
`0` may be negative.  This is how the brackets with the current, which cost nothing, make up for
the gauge parameter `D⁺`, of the degree `1` (Supplement `S-prop:current-terms`(d)).

## Main statements

* `IsOneLoopMixedJet.mono_of_apply_zero`, `IsOneLoopMixedJet.comp_of_nonneg_or_apply_zero`.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology InnerProductSpace Topology

attribute [local instance] AddAction.prodSnd

variable {D D' D'' E E₀ E₀' E₀'' V₀ V₀' V₀'' : Type*} [Fintype D] [Fintype D'] [Fintype D'']
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup E₀'] [InnerProductSpace ℝ E₀'] [FiniteDimensional ℝ E₀']
  [NormedAddCommGroup E₀''] [InnerProductSpace ℝ E₀''] [FiniteDimensional ℝ E₀'']
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₀'] [Module ℂ V₀'] [AddCommGroup V₀'']
  [Module ℂ V₀''] {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y Y' Y'' : α → Type*} [∀ a, Fintype (Y a)] [∀ a, Fintype (Y' a)] [∀ a, Fintype (Y'' a)]
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)]
  [∀ a, AddAction (Site (K a)) (Y'' a)]
  {l : Filter α} {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)}
  {c' : ∀ a, FundamentalChart (Site (K a)) D' (Y' a)}
  {c'' : ∀ a, FundamentalChart (Site (K a)) D'' (Y'' a)}
  {e₀ : RealForm E₀ V₀} {e₀' : RealForm E₀' V₀'} {e₀'' : RealForm E₀'' V₀''}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
  {σ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y' a ↦ E₀')}
  {τ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y'' a ↦ E₀'')}
  {w w' κ κ' M M' : ℝ}

namespace IsOneLoopMixedJet

variable {F : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'}

omit [Fintype D] [Fintype D'] [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E₀']
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, AddAction (Site (K a)) (Y' a)] in
/-- The vertex family of a family which vanishes at `0` vanishes there. -/
private theorem eventually_family_apply_zero {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y' a ↦ E₀'} {μ ν : Fin 4}
    (hd : ∀ᶠ a in l, ∀ q,
      MixedJetEq (fun p ↦ F a q (componentField E _ 1 ν p.1, componentField E _ 0 μ p.2))
        fun p ↦ A a q (componentField E _ 1 1 p.1 + componentField E _ 0 0 p.2))
    (h0 : ∀ᶠ a in l, ∀ q, F a q 0 = 0) : ∀ᶠ a in l, ∀ q, A a q 0 = 0 :=
  (hd.and h0).mono fun a ha q ↦ by
    simpa [Prod.mk_zero_zero, ha.2 q] using (ha.1 q).apply_zero.symm

omit [FiniteDimensional ℝ E₀'] in
/-- **The degrees of a family which vanishes at `0`**: only those of its vertices matter, `w + κ`
for one insertion and `w + 2κ` for two.  The degree at `0` may be negative. -/
theorem mono_of_apply_zero (h : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w κ M)
    (h0 : ∀ᶠ a in l, ∀ q, F a q 0 = 0) (h₁ : w + κ ≤ w' + κ') (h₂ : w + 2 * κ ≤ w' + 2 * κ') :
    IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w' κ' M := fun μ ν ↦ by
  obtain ⟨A, hA, hd⟩ := h μ ν
  exact ⟨A, hA.mono_of_apply_zero (eventually_family_apply_zero hd h0) h₁ h₂, hd⟩

variable [FiniteDimensional ℝ E]

/-- **The mixed jet of a composite**: the degree of a factor which vanishes at `0` may be
negative. -/
theorem comp_of_nonneg_or_apply_zero {Γ : ∀ a, Site (K a) →
      (Fin 4 × Site (K a) → E) × (Fin 4 × Site (K a) → E) →
      PiLp 2 (fun _ : Y' a ↦ E₀') →L[ℝ] PiLp 2 fun _ : Y'' a ↦ E₀''}
    (hΓ : IsOneLoopMixedJet l c' c'' e₀' e₀'' σ τ Γ w κ M)
    (hF : IsOneLoopMixedJet l c c' e₀ e₀' ρ σ F w' κ M')
    (hw : 0 ≤ w ∨ ∀ᶠ a in l, ∀ q, Γ a q 0 = 0) (hw' : 0 ≤ w' ∨ ∀ᶠ a in l, ∀ q, F a q 0 = 0)
    {v : ℝ} (hv : w + w' = v) :
    IsOneLoopMixedJet l c c'' e₀ e₀'' ρ τ (fun a q p ↦ Γ a q p ∘L F a q p) v κ (6 * M * M') :=
  fun μ ν ↦ by
  obtain ⟨A, hA, hd⟩ := hΓ μ ν
  obtain ⟨A₁, hA₁, hd₁⟩ := hF μ ν
  exact ⟨_, hA.comp_of_nonneg_or_apply_zero hA₁
    (hw.imp_right (eventually_family_apply_zero hd))
    (hw'.imp_right (eventually_family_apply_zero hd₁)) hv,
    (hd.and hd₁).mono fun a ha q ↦ (ha.1 q).clm_comp (ha.2 q)⟩

end IsOneLoopMixedJet

end CoreLean.WilsonLoop
