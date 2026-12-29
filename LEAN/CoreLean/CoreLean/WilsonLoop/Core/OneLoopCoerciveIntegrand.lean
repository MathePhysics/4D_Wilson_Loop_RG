module

public import CoreLean.WilsonLoop.Core.OneLoopSymbolSplit
public import CoreLean.WilsonLoop.Core.OneLoopVertexFamilyCoercive

/-!
# The one-loop integrand of a coercive vertex family

The second-order coefficient of `½ log det A` on a coset is the trace over the fibres of the
one-loop integrand of the family `A` with the propagator `A(0)⁻¹` (Supplement
`S-prop:current-terms`(d), `S-eq:theta-trace`).  If `A(0) ≥ γ` on the large tori, then the
propagator has a bounded symbol, and the integrand is a sum of two one-loop fibre symbols whose
constant depends on `γ`, on the bounds of the family and on the dimension of the cell only.

## Main statements

* `IsOneLoopVertexFamily.exists_oneLoopFibreSymbol_blochFibreIntegrand_of_coercive`.

## References

* Supplement `S-prop:current-terms`(d), `S-eq:theta-trace`, `S-lem:coercive-step`.
-/

@[expose] public section

open Filter Representation AddAction Module
open scoped InnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology Matrix.Norms.L2Operator

attribute [local instance] AddAction.prodSnd

namespace IsOneLoopVertexFamily

variable {D E E₀ V₀ : Type*} [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [AddCommGroup V₀] [Module ℂ V₀] {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)]
  {Y : α → Type*} [∀ a, Fintype (Y a)] [∀ a, AddAction (Site (K a)) (Y a)] {l : Filter α}
  {c : ∀ a, FundamentalChart (Site (K a)) D (Y a)} {e₀ : RealForm E₀ V₀}
  {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (PiLp 2 fun _ : Y a ↦ E₀)}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) →
    PiLp 2 (fun _ : Y a ↦ E₀) →L[ℝ] PiLp 2 fun _ : Y a ↦ E₀} {κ M γ d : ℝ}

/-- **The one-loop integrand of a coercive vertex family** (Supplement `S-prop:current-terms`(d),
`S-eq:theta-trace`): if `A` has one-loop bounds of the degree `0` with the cost `κ ≥ 0` of an
insertion and `A(0) ≥ γ > 0` on the large tori, then on the large tori the summand of the trace at
`χ ∉ ℤψ_q`, with the propagator `A(0)⁻¹`, is `τ_χ + τ'_{χ - ψ_q}` for one-loop fibre symbols `τ`,
`τ'` of any total degree `d ≥ 2κ`. -/
theorem exists_oneLoopFibreSymbol_blochFibreIntegrand_of_coercive [l.NeBot]
    (hK : Tendsto K l atTop) (hA : IsOneLoopVertexFamily l c c e₀ e₀ ρ ρ A 0 κ M) (hγ : 0 < γ)
    (hc : ∀ᶠ a in l, ∀ q f, γ * ‖f‖ ^ 2 ≤ ⟪f, A a q 0 f⟫_ℝ) (hd : 2 * κ ≤ d) :
    ∃ τ τ' : OneLoopFibreSymbol l K 4 (Matrix (Fin 4) (Fin 4) ℂ) d
        (64 * finrank ℂ (D → V₀) * (2 * coerciveInverseConst γ M * M +
          8 * coerciveInverseConst γ M ^ 2 * M ^ 2)),
      ∀ᶠ a in l, ∀ q : Site (K a), q ≠ 0 → ∀ χ ∉ AddSubgroup.zmultiples (planeWave q),
        blochFibreIntegrand (translation ℂ V₀ (Site (K a)) (Y a))
            (RealForm.piLp (fun _ : Y a ↦ e₀) 2) (Ring.inverse (A a q 0)) (A a q) q χ =
          τ.fibre a q χ + τ'.fibre a q (χ - planeWave q) := by
  have := e₀.finiteDimensional_complex
  obtain ⟨s, hs, hsb⟩ := hA
  obtain ⟨h₀, h₁⟩ := hs.symbol_ringInverse_zero_of_coercive hK hsb.zero_order hγ hc
  refine hs.exists_oneLoopFibreSymbol_blochFibreIntegrand_eq_add hsb
    (b := fun a q ↦ Ring.inverse (A a q 0)) (hs.isCovariantNear.mono fun a ha q ↦ ?_)
    h₀ h₁ le_rfl (by simpa) (by simpa)
  rw [ContinuousLinearMap.coe_ringInverse]
  exact (ha q).isIntertwiningMap_apply_zero.ringInverse

end IsOneLoopVertexFamily

end CoreLean.WilsonLoop
